import Langlands.Covering.BrylinskiDeligne.LocalSplitCoverIntegral

/-! # Compatible characters of `T(𝒪)` exist when `Y / Y^sc` is free

This module proves `CompatibleCharacterExistsStatement`. Let `F` be a nonarchimedean local field
containing a primitive `n`-th root of unity, `p` a split pinning with cocharacter lattice `Y`
and coroot lattice `Y^sc = CorootLattice p`, and `(D, η)` a bisector datum.

* `exists_corootLatticeRetraction`: if `Y / Y^sc` is free, it is projective, and there is a
  linear map `pr : Y → Y^sc` that is the identity on `Y^sc`.
* `unitLatticeCharacter hζ ξ hT`: for a homomorphism `ξ : Y → Fˣ`, the character of
  `T(F) = Fˣ ⊗ Y` (`TorusSymbol.unitsTensorPointEquiv`) sending `y(a)` to the Hilbert symbol
  `(ξ(y), a)ₙ`; it is well defined because the Hilbert symbol is bimultiplicative.
* `exists_integralCharacter`: with `ξ = η ∘ pr`, the restriction of `unitLatticeCharacter` to
  `T(𝒪)` sends `α^∨(u)` to `(η(α^∨), u)ₙ` for every simple coroot `α^∨`, since `pr α^∨ = α^∨`.
* `compatibleCharacterExists`: the proof of `CompatibleCharacterExistsStatement`.

The argument is the extension of the residual data from `Y^sc` to `Y` in Gan–Gao, *The
Langlands–Weissman program for Brylinski–Deligne extensions*, Astérisque 398 (2018), §4.3
(printed p. 208) and Theorem 4.2 (printed p. 211).
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.KTheory
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Covering.BrylinskiDeligne.LocalSplitCover

set_option autoImplicit false

section Projection

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- If `Y / Y^sc` is a free `ℤ`-module, there is a linear projection `Y → Y^sc` that is the
identity on `Y^sc`. -/
theorem exists_corootLatticeRetraction
    (hfree : Module.Free ℤ (cocharacterLattice p.torus ⧸ CorootLattice p)) :
    ∃ pr : cocharacterLattice p.torus →ₗ[ℤ] CorootLattice p,
      ∀ y : CorootLattice p, pr (corootLatticeInclusion p y) = y := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (CorootLattice p).mkQ LinearMap.id
    (CorootLattice p).mkQ_surjective
  have hmem : ∀ y : cocharacterLattice p.torus,
      y - s ((CorootLattice p).mkQ y) ∈ CorootLattice p := by
    intro y
    have h1 : (CorootLattice p).mkQ (s ((CorootLattice p).mkQ y)) = (CorootLattice p).mkQ y :=
      LinearMap.congr_fun hs _
    have h2 : y - s ((CorootLattice p).mkQ y) ∈ LinearMap.ker (CorootLattice p).mkQ := by
      rw [LinearMap.mem_ker, map_sub, h1, sub_self]
    rwa [Submodule.ker_mkQ] at h2
  refine ⟨LinearMap.codRestrict (CorootLattice p)
    (LinearMap.id - s ∘ₗ (CorootLattice p).mkQ) hmem, ?_⟩
  intro y
  apply Subtype.ext
  have hy : (CorootLattice p).mkQ (corootLatticeInclusion p y) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact y.2
  change corootLatticeInclusion p y - s ((CorootLattice p).mkQ (corootLatticeInclusion p y)) =
    (y : cocharacterLattice p.torus)
  rw [hy, map_zero, sub_zero]
  rfl

end Projection

section Character

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (ξ : Multiplicative (cocharacterLattice T) →* Fˣ)

private theorem hilbertPairing_zpow_left (x a : Fˣ) (k : ℤ) :
    LocalTorusCover.hilbertPairing hζ (x ^ k) a = LocalTorusCover.hilbertPairing hζ x a ^ k := by
  rw [map_zpow]
  rfl

/-- The biadditive pairing `(a, y) ↦ (ξ(y), a)ₙ` on `Fˣ × Y`. -/
private def unitLatticePairing :
    Additive Fˣ →+ cocharacterLattice T →+ Additive (rootsOfUnity n F) :=
  AddMonoidHom.mk'
    (fun a => AddMonoidHom.mk'
      (fun y => Additive.ofMul
        (LocalTorusCover.hilbertPairing hζ (ξ (Multiplicative.ofAdd y)) a.toMul))
      fun y z => by rw [ofAdd_add, map_mul, map_mul, MonoidHom.mul_apply, ofMul_mul])
    fun a b => AddMonoidHom.ext fun y => by
      change Additive.ofMul
          (LocalTorusCover.hilbertPairing hζ (ξ (Multiplicative.ofAdd y)) (a + b).toMul) =
        Additive.ofMul
            (LocalTorusCover.hilbertPairing hζ (ξ (Multiplicative.ofAdd y)) a.toMul) +
          Additive.ofMul
            (LocalTorusCover.hilbertPairing hζ (ξ (Multiplicative.ofAdd y)) b.toMul)
      rw [toMul_add, map_mul, ofMul_mul]

/-- The pairing `(a, y) ↦ (ξ(y), a)ₙ` on `Fˣ ⊗ Y`. -/
private def unitLatticeTensor :
    Additive Fˣ ⊗[ULift.{u} ℤ] cocharacterLattice T →+ Additive (rootsOfUnity n F) :=
  TensorProduct.liftAddHom (unitLatticePairing hζ ξ) fun r a y => by
    change Additive.ofMul
        (LocalTorusCover.hilbertPairing hζ (ξ (Multiplicative.ofAdd y)) (r.down • a).toMul) =
      Additive.ofMul
        (LocalTorusCover.hilbertPairing hζ (ξ (Multiplicative.ofAdd (r.down • y))) a.toMul)
    rw [toMul_zsmul, ofAdd_zsmul, map_zpow ξ, hilbertPairing_zpow_left,
      map_zpow (LocalTorusCover.hilbertPairing hζ (ξ (Multiplicative.ofAdd y)))]

variable (hT : IsSplitTorus T.toGrp)

/-- The character of `T(F) = Y ⊗ Fˣ` sending `y(a)` to the Hilbert symbol `(ξ(y), a)ₙ`. -/
def unitLatticeCharacter : rationalPoints T.toGrp →* rootsOfUnity n F :=
  MonoidHom.toAdditive.symm
    ((unitLatticeTensor hζ ξ).comp
      (TorusSymbol.unitsTensorPointEquiv hT).symm.toLinearMap.toAddMonoidHom)

@[simp] theorem unitLatticeCharacter_cocharacterPoint (y : cocharacterLattice T) (a : Fˣ) :
    unitLatticeCharacter hζ ξ hT (TorusSymbol.cocharacterPoint y a) =
      hilbertNormResidue hζ (ξ (Multiplicative.ofAdd y)) a := by
  change (unitLatticeTensor hζ ξ ((TorusSymbol.unitsTensorPointEquiv hT).symm
    (Additive.ofMul (TorusSymbol.cocharacterPoint y a)))).toMul = _
  rw [← TorusSymbol.unitsTensorPointEquiv_tmul hT a y, LinearEquiv.symm_apply_apply]
  rfl

end Character

section Existence

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {p : SplitPinning G}
  {Q : WeylInvariantQuadraticForm p} (δ : BisectorDatum p Q)

/-- If `Y / Y^sc` is free, some character `χ` of `T(𝒪)` satisfies
`χ(α^∨(u)) = (η(α^∨), u)ₙ` for every simple coroot `α^∨` and every `u` of order zero: the
restriction to `T(𝒪)` of the character `y(a) ↦ (η(pr y), a)ₙ` of `T(F)`, for a retraction
`pr : Y → Y^sc`. -/
theorem exists_integralCharacter
    (hfree : Module.Free ℤ (cocharacterLattice p.torus ⧸ CorootLattice p)) :
    ∃ χ : LocalTorusCover.integralPoints p.torus →* rootsOfUnity n F,
      ∀ (j : p.base.support) (u : Fˣ) (hu : u ∈ (LocalTorusCover.orderHom F).ker),
        χ ⟨TorusSymbol.cocharacterPoint (p.rootDatum.coroot j) u,
            LocalTorusCover.cocharacterPoint_mem_integralPoints _ hu⟩ =
          hilbertNormResidue hζ (δ.eta (Multiplicative.ofAdd (simpleCorootBasis p j))) u := by
  obtain ⟨pr, hpr⟩ := exists_corootLatticeRetraction p hfree
  let ξ : Multiplicative (cocharacterLattice p.torus) →* Fˣ :=
    δ.eta.comp (AddMonoidHom.toMultiplicative pr.toAddMonoidHom)
  refine ⟨(unitLatticeCharacter hζ ξ p.isSplitTorus).comp
    (LocalTorusCover.integralPoints p.torus).subtype, ?_⟩
  intro j u hu
  change unitLatticeCharacter hζ ξ p.isSplitTorus
    (TorusSymbol.cocharacterPoint (p.rootDatum.coroot j) u) = _
  rw [unitLatticeCharacter_cocharacterPoint, ← corootLatticeInclusion_simpleCorootBasis]
  change hilbertNormResidue hζ (δ.eta (Multiplicative.ofAdd
    (pr (corootLatticeInclusion p (simpleCorootBasis p j))))) u = _
  rw [hpr]

/-- **Compatible characters exist when `Y / Y^sc` is free** (Gan–Gao, §4.3 and Theorem 4.2):
the proof of `CompatibleCharacterExistsStatement`. -/
theorem compatibleCharacterExists : CompatibleCharacterExistsStatement.{u} := by
  intro F _ _ _ _ n _ hζ G _ p Q δ hfree
  exact exists_integralCharacter hζ δ hfree

end Existence

end Langlands.Covering.BrylinskiDeligne.LocalSplitCover
