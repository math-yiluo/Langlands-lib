import Langlands.Representation.Tensor.SmoothSubquotients
import Langlands.Representation.Category.DisjointConstituentCoproduct
import Langlands.Representation.Aubert.General.RationalRootAssociationCuspidalityTransport
import Langlands.Representation.Category.Abelian
import Langlands.Representation.Plancherel.UnramifiedCharacters
import Langlands.Representation.Plancherel.RationalCharacterValuation
import Langlands.Representation.Geometric.SelfIntersectionPiece
import Langlands.Representation.Geometric.IdentityDoubleCoset
import Langlands.GroupScheme.Rational.SplitComponentLeviPoints
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism

/-! # Twisted intertwiners between objects of an unramified-twist block

For a topological group `Γ`, a subgroup `Ξ` of continuous characters and a representation
`ρ`, the twist block of `ρ` consists of the representations all of whose irreducible
subquotients are twists `ρ ⊗ χ` with `χ ∈ Ξ`. Let `α` be a continuous automorphism of `Γ`
such that `Ξ` is stable under composition with `α⁻¹`, and such that the pullback along `α`
of a twist `ρ ⊗ χ`, `χ ∈ Ξ`, is never isomorphic to `ρ`. Then every linear map `S : X → W`
between objects of the block with `S (X (α m) y) = W m (S y)` vanishes: otherwise some
irreducible subquotient `τ` of `W` has its pullback along `α⁻¹` among the subquotients of
`X`, so `τ` and that pullback are both twists of `ρ`, and the pullback along `α` of a twist
of `ρ` is isomorphic to `ρ`.

For a rational parabolic `P = MN` of `G`, this gives the vanishing of maps from the graded
pieces of the geometric lemma for `(P, P)` at a double coset `P z P` with `z ∉ M(F)`, out of
a supercuspidal object of the block, into an object of the block, when no `g ∉ M(F)`
normalizing `M` carries `ρ` to an unramified twist of itself. It is used for Renard 2026,
VII.1.3, Corollary (iii).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

section TwistBlock

universe uG uV

variable {Γ : Type uG} [Group Γ] [TopologicalSpace Γ]

/-- `σ` is the twist of `ρ` by a character in `Ξ`: there is a linear equivalence
`T : ρ ≃ σ` with `χ(m) • T (ρ m x) = σ m (T x)`. -/
def IsTwistBy (Ξ : Subgroup (Γ →ₜ* ℂˣ)) (ρ σ : SmoothRep.{0, uG, uV} ℂ Γ) : Prop :=
  ∃ ψ : Ξ, ∃ T : ρ ≃ₗ[ℂ] σ, ∀ (m : Γ) (x : ρ),
    (((ψ : Γ →ₜ* ℂˣ) m : ℂˣ) : ℂ) • T (ρ.representation m x) = σ.representation m (T x)

/-- Every irreducible subquotient of `X` is a twist of `ρ` by a character in `Ξ`. -/
def InTwistBlock (Ξ : Subgroup (Γ →ₜ* ℂˣ)) (ρ X : SmoothRep.{0, uG, uV} ℂ Γ) : Prop :=
  ∀ σ : SmoothRep.{0, uG, uV} ℂ Γ, σ.IsIrreducible → SmoothRep.IsSubquotient σ X →
    IsTwistBy Ξ ρ σ

/-- Transitivity of actual smooth subquotients. -/
theorem isSubquotient_trans' {A B C : SmoothRep.{0, uG, uV} ℂ Γ}
    (h₁ : SmoothRep.IsSubquotient A B) (h₂ : SmoothRep.IsSubquotient B C) :
    SmoothRep.IsSubquotient A C :=
  SmoothRep.isSubquotient_iff_representation.mpr
    ((SmoothRep.isSubquotient_iff_representation.mp h₂).trans
      (SmoothRep.isSubquotient_iff_representation.mp h₁))

/-- A subquotient of the pullback of `X` along `α` pulls back along `α⁻¹` to a subquotient
of `X`. -/
theorem isSubquotient_pullback_symm_of_isSubquotient_pullback (α : Γ ≃ₜ* Γ)
    {τ X : SmoothRep.{0, uG, uV} ℂ Γ}
    (h : SmoothRep.IsSubquotient τ (SmoothRep.pullback α X)) :
    SmoothRep.IsSubquotient (SmoothRep.pullback α.symm τ) X := by
  have h' := (SmoothRep.isSubquotient_iff_representation.mp h).comp α.symm.toMonoidHom
  have hX : (X.representation.comp α.toMonoidHom).comp α.symm.toMonoidHom =
      X.representation := by
    ext g v
    change X.representation (α (α.symm g)) v = X.representation g v
    rw [α.apply_symm_apply]
  refine SmoothRep.isSubquotient_iff_representation.mpr ?_
  change WeylBranchPieces.IsSubquotient
    ((X.representation.comp α.toMonoidHom).comp α.symm.toMonoidHom)
    (τ.representation.comp α.symm.toMonoidHom) at h'
  rwa [hX] at h'

/-- A nonzero linear map `S : X → W` with `S (X (α m) y) = W m (S y)` produces an irreducible
`τ` that is a subquotient of `W` and whose pullback along `α⁻¹` is a subquotient of `X`. -/
theorem exists_isIrreducible_of_twisted_ne_zero (α : Γ ≃ₜ* Γ)
    {X W : SmoothRep.{0, uG, uV} ℂ Γ} (S : X →ₗ[ℂ] W)
    (hS : ∀ (m : Γ) (y : X), S (X.representation (α m) y) = W.representation m (S y))
    (h0 : S ≠ 0) :
    ∃ τ : SmoothRep.{0, uG, uV} ℂ Γ, τ.IsIrreducible ∧ SmoothRep.IsSubquotient τ W ∧
      SmoothRep.IsSubquotient (SmoothRep.pullback α.symm τ) X := by
  let f : SmoothRep.pullback α X ⟶ W :=
    SmoothRep.ofHom
      { toLinearMap := S
        isIntertwining' := fun m => LinearMap.ext fun y => hS m y }
  by_contra hne
  push Not at hne
  have hf : f = 0 := SmoothRep.hom_eq_zero_of_no_common_irreducibleSubquotient
    (fun τ hτ hτX hτW => hne τ hτ hτW
      (isSubquotient_pullback_symm_of_isSubquotient_pullback α hτX)) f
  apply h0
  ext y
  have hy := congrArg (fun g : SmoothRep.pullback α X ⟶ W => SmoothRep.hom g y) hf
  exact hy

/-- Twisted intertwiners inside a twist block vanish: if `α` carries no twist of `ρ` by `Ξ`
to `ρ`, and `Ξ` is stable under composition with `α⁻¹`, every linear map `S : X → W`
between objects of the block with `S (X (α m) y) = W m (S y)` is zero. -/
theorem twisted_eq_zero_of_inTwistBlock (Ξ : Subgroup (Γ →ₜ* ℂˣ))
    (ρ : SmoothRep.{0, uG, uV} ℂ Γ) (α : Γ ≃ₜ* Γ)
    (hΞ : ∀ χ : Ξ, ∃ χ' : Ξ, ∀ m : Γ, (χ' : Γ →ₜ* ℂˣ) (α m) = (χ : Γ →ₜ* ℂˣ) m)
    (hw : ¬ ∃ χ : Ξ, ∃ T : ρ ≃ₗ[ℂ] ρ, ∀ (m : Γ) (x : ρ),
      T (ρ.representation m x) =
        (((χ : Γ →ₜ* ℂˣ) (α m) : ℂˣ) : ℂ) • ρ.representation (α m) (T x))
    {X W : SmoothRep.{0, uG, uV} ℂ Γ} (hX : InTwistBlock Ξ ρ X) (hW : InTwistBlock Ξ ρ W)
    (S : X →ₗ[ℂ] W)
    (hS : ∀ (m : Γ) (y : X), S (X.representation (α m) y) = W.representation m (S y)) :
    S = 0 := by
  by_contra h0
  obtain ⟨τ, hτ, hτW, hτX⟩ := exists_isIrreducible_of_twisted_ne_zero α S hS h0
  obtain ⟨χ₂, T₂, hT₂⟩ := hW τ hτ hτW
  have hτ' : (SmoothRep.pullback α.symm τ).IsIrreducible :=
    (SmoothRep.isIrreducible_pullbackFunctor_obj_iff α.symm τ).mpr hτ
  obtain ⟨χ₁, T₁, hT₁⟩ := hX _ hτ' hτX
  obtain ⟨χ₂', hχ₂'⟩ := hΞ χ₂
  let T₁' : ρ ≃ₗ[ℂ] τ := T₁
  apply hw
  refine ⟨χ₁ * χ₂'⁻¹, T₂.trans T₁'.symm, ?_⟩
  intro m x
  have h₁ : T₂ (ρ.representation m x) =
      ((((χ₂ : Γ →ₜ* ℂˣ) m)⁻¹ : ℂˣ) : ℂ) • τ.representation m (T₂ x) := by
    rw [← hT₂ m x, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have h₂ : ∀ y : τ, τ.representation m y =
      (((χ₁ : Γ →ₜ* ℂˣ) (α m) : ℂˣ) : ℂ) • T₁' (ρ.representation (α m) (T₁'.symm y)) := by
    intro y
    have := hT₁ (α m) (T₁'.symm y)
    change (((χ₁ : Γ →ₜ* ℂˣ) (α m) : ℂˣ) : ℂ) • T₁' (ρ.representation (α m) (T₁'.symm y)) =
      τ.representation (α.symm (α m)) (T₁' (T₁'.symm y)) at this
    rw [this, LinearEquiv.apply_symm_apply, α.symm_apply_apply]
  simp only [LinearEquiv.trans_apply]
  rw [h₁, map_smul, h₂, map_smul, LinearEquiv.symm_apply_apply, smul_smul]
  congr 1
  change _ = ((((χ₁ : Γ →ₜ* ℂˣ) (α m)) * ((χ₂' : Γ →ₜ* ℂˣ) (α m))⁻¹ : ℂˣ) : ℂ)
  rw [hχ₂' m]
  push_cast
  ring

end TwistBlock

open GroupScheme

universe u v

section Comap

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {H M : GroupScheme (Spec (CommRingCat.of k))}
  [TopologicalSpace (rationalPoints H)] [TopologicalSpace (rationalPoints M)]

/-- The pullback of an unramified character of `M(F)` along the point map of a homomorphism
`f : H ⟶ M` with continuous point map is an unramified character of `H(F)`: the rational
characters of `M` restrict to rational characters of `H`. -/
def unramifiedCharacterComap (f : H ⟶ M) (hf : Continuous (rationalPoints.map f))
    (ψ : Plancherel.unramifiedCharacters
      (fun c : rationalCharacters M => (Plancherel.rationalNormCharacters M c).toMul)) :
    Plancherel.unramifiedCharacters
      (fun c : rationalCharacters H => (Plancherel.rationalNormCharacters H c).toMul) :=
  ⟨(ψ : rationalPoints M →ₜ* ℂˣ).comp ⟨rationalPoints.map f, hf⟩, by
    intro h hh
    change (ψ : rationalPoints M →ₜ* ℂˣ) (rationalPoints.map f h) = 1
    apply ψ.property
    change rationalPoints.map f h ∈ Plancherel.rationalCommonNormKernel M
    change h ∈ Plancherel.rationalCommonNormKernel H at hh
    rw [Plancherel.mem_rationalCommonNormKernel] at hh ⊢
    intro c
    rw [← rationalCharacterEval_characterRestrict]
    exact hh (characterRestrict f c)⟩

@[simp]
theorem unramifiedCharacterComap_apply (f : H ⟶ M) (hf : Continuous (rationalPoints.map f))
    (ψ : Plancherel.unramifiedCharacters
      (fun c : rationalCharacters M => (Plancherel.rationalNormCharacters M c).toMul))
    (h : rationalPoints H) :
    ((unramifiedCharacterComap f hf ψ : Plancherel.unramifiedCharacters _) :
        rationalPoints H →ₜ* ℂˣ) h =
      (ψ : rationalPoints M →ₜ* ℂˣ) (rationalPoints.map f h) :=
  rfl

/-- The continuous group automorphism of `M(F)` given by an automorphism `φ` of `M` whose
point maps are continuous. -/
def rationalPointsContinuousMulEquiv (φ : M ≅ M) (h₁ : Continuous (rationalPoints.map φ.hom))
    (h₂ : Continuous (rationalPoints.map φ.inv)) :
    rationalPoints M ≃ₜ* rationalPoints M :=
  { rationalPoints.mapEquiv φ with
    continuous_toFun := h₁
    continuous_invFun := h₂ }

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
@[simp]
theorem rationalPointsContinuousMulEquiv_apply (φ : M ≅ M)
    (h₁ : Continuous (rationalPoints.map φ.hom)) (h₂ : Continuous (rationalPoints.map φ.inv))
    (m : rationalPoints M) :
    rationalPointsContinuousMulEquiv φ h₁ h₂ m = rationalPoints.map φ.hom m :=
  rfl

/-- Unramified characters are stable under composition with the inverse of an automorphism
of `M(F)` coming from `M`. -/
theorem exists_unramifiedCharacter_comp_rationalPointsContinuousMulEquiv (φ : M ≅ M)
    (h₁ : Continuous (rationalPoints.map φ.hom)) (h₂ : Continuous (rationalPoints.map φ.inv))
    (χ : Plancherel.unramifiedCharacters
      (fun c : rationalCharacters M => (Plancherel.rationalNormCharacters M c).toMul)) :
    ∃ χ' : Plancherel.unramifiedCharacters
        (fun c : rationalCharacters M => (Plancherel.rationalNormCharacters M c).toMul),
      ∀ m : rationalPoints M, (χ' : rationalPoints M →ₜ* ℂˣ)
          (rationalPointsContinuousMulEquiv φ h₁ h₂ m) = (χ : rationalPoints M →ₜ* ℂˣ) m := by
  refine ⟨unramifiedCharacterComap φ.inv h₂ χ, fun m => ?_⟩
  rw [unramifiedCharacterComap_apply, rationalPointsContinuousMulEquiv_apply,
    ← pointMap_comp_apply, φ.hom_inv_id]
  rfl

end Comap

section Pieces

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G P M U : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance blockTwistsPiecePointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  {p : P ⟶ G} {l : M ⟶ P} {r : U ⟶ P}
  {hp : IsParabolicSubgroup p} {hl : IsRationalLeviSubgroup l}
  {hr : LeviSubgroup.IsGeometricUnipotentRadical r} {hmul : IsIso (subgroupMultiplication l r)}

/-- Maps out of a graded piece of the geometric lemma for `(P, P)` at a double coset
`P z P` with `z ∉ M(F)`, from a supercuspidal object `X` of the twist block of `ρ` to an
object `W` of the block, vanish when no `g ∉ M(F)` normalizing `M` carries `ρ` to an
unramified twist of itself. -/
theorem pieceFunctor_hom_eq_zero_of_inTwistBlock {z : rationalPoints G}
    (D : GeometricLemmaIntersectionDatum p l r hp hr hl hmul p l r hp hr hl hmul z)
    (hz : z ∉ pointImage (l ≫ p))
    (ρ : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M))
    (hw : letI := leviPointTopology l hl
      ¬ ∃ (g : rationalPoints G) (φ : M ≅ M),
        φ.hom ≫ l ≫ p = l ≫ p ≫ (G.innerIso g).hom ∧ g ∉ pointImage (l ≫ p) ∧
        ∃ ψ : Plancherel.unramifiedCharacters
            (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul),
          ∃ T : ρ ≃ₗ[ℂ] ρ, ∀ (m : rationalPoints M) (x : ρ),
            T (ρ.representation m x) =
              (((ψ : rationalPoints M →ₜ* ℂˣ) (rationalPoints.map φ.hom m) : ℂˣ) : ℂ) •
                ρ.representation (rationalPoints.map φ.hom m) (T x))
    {X W : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M)}
    (hX : letI := leviPointTopology l hl
      InTwistBlock (Plancherel.unramifiedCharacters
        (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul)) ρ X)
    (hW : letI := leviPointTopology l hl
      InTwistBlock (Plancherel.unramifiedCharacters
        (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul)) ρ W)
    (hsc : haveI := hl.isConnectedReductive.isAffineHom
      letI := leviPointTopology l hl
      haveI := leviPoints_locallyCompactSpace p l hp hl
      haveI := leviPoints_nonarchimedeanGroup p l hp hl
      ∀ (P' M' U' : GroupScheme (Spec (CommRingCat.of k)))
        (p' : P' ⟶ M) (l' : M' ⟶ P') (r' : U' ⟶ P')
        (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
        (hr' : LeviSubgroup.IsGeometricUnipotentRadical r')
        (hmul' : IsIso (subgroupMultiplication l' r')),
        ¬ IsIso p' → Subsingleton ((jacquetFunctor p' l' r' hp' hr' hl' hmul').obj X))
    (f : letI := leviPointTopology l hl
      D.pieceFunctor.obj X ⟶ SmoothRep.toRep.obj W) :
    f = 0 := by
  have := hl.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  rcases D.subsingleton_or_exists_selfPieceEquiv X hsc with hzero | ⟨_, ψ, hψ, T, hT⟩
  · apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  · have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
    have h₁ : Continuous (rationalPoints.map ψ.hom) := continuous_rationalPoints_map (F := k) ψ.hom
    have h₂ : Continuous (rationalPoints.map ψ.inv) := continuous_rationalPoints_map (F := k) ψ.inv
    let α := rationalPointsContinuousMulEquiv ψ h₁ h₂
    let S : X →ₗ[ℂ] W := f.hom.toLinearMap ∘ₗ T.symm.toLinearMap
    have hS : ∀ (m : rationalPoints M) (y : X),
        S (X.representation (α m) y) = W.representation m (S y) := by
      intro m y
      have hinv : T.symm (X.representation (α m) y) =
          (D.pieceFunctor.obj X).ρ m (T.symm y) := by
        apply T.injective
        rw [T.apply_symm_apply, hT, T.apply_symm_apply]
        rfl
      change f.hom (T.symm (X.representation (α m) y)) = W.representation m (f.hom (T.symm y))
      rw [hinv]
      exact Rep.hom_comm_apply f m (T.symm y)
    have hS0 := twisted_eq_zero_of_inTwistBlock _ ρ α
      (exists_unramifiedCharacter_comp_rationalPointsContinuousMulEquiv ψ h₁ h₂)
      (fun ⟨χ, T', hT'⟩ => hw ⟨z, ψ, hψ, hz, χ, T', hT'⟩) hX hW S hS
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    have := LinearMap.congr_fun hS0 (T x)
    simpa [S] using this

end Pieces

end Langlands.Aubert.General.RepresentedParabolic
