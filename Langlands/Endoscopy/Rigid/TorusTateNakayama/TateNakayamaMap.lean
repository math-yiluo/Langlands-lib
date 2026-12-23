import Langlands.Endoscopy.Rigid.TorusTateNakayama.Archimedean
import Langlands.Endoscopy.Rigid.TorusTateNakayama.Nonarchimedean
import Langlands.Endoscopy.Rigid.KottwitzFields
import Langlands.Endoscopy.Rigid.TorusLevelEvaluation

/-! # The Tate–Nakayama isomorphism of a torus over a local field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Rigid

open Langlands.GroupScheme Langlands.GroupScheme.TorusPointsTensorGalois
open Representation Multiplicative LocalDuality GaloisCohomology ProfiniteCohomology

/-- `d : H¹(F, T) ≃ (X_*(T)_Γ)_tor` is the Tate–Nakayama isomorphism of the torus `T` with
respect to the local invariant `inv`, in Kaletha's explicit form: for every level `i = (E/F, n)`
whose subgroup `Gal(K/E)` fixes `X_*(T)`, every fundamental cocycle `c` of `i` with respect to
`inv`, and every `λ ∈ X_*(T)` with torsion coinvariant class `ξ`, the class `d⁻¹(ξ)` is the
class of a locally constant cocycle equal to the Tate–Nakayama cochain
`σ ↦ ∏_{a ∈ Γ_{E/F}} (σ a λ)(c(σ, a))`. -/
def IsTateNakayamaMap {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (inv : cohomology (unitsModule F K) 2 → ClassFieldTheory.Local.RationalModIntegers)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (d : TorusH1 F K T ≃* TorusClasses F K T) :
    Prop :=
  ∀ (i : Level F K) (c : i.Quot → i.Quot → Kˣ), IsFundamentalCocycle inv i c →
    (∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K T, torusAction F K T σ m = m) →
    ∀ (ξ : TorsionCoinvariants (torusAction F K T)) (lam : Ylat F K T),
      Coinvariants.mk (torusAction F K T) lam = ξ.val →
      ∃ (zc : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)))
        (hz : IsLocallyConstant zc.val),
        zc.val = tateNakayamaCochain i c lam ∧ d.symm (ofAdd ξ) = lcClass zc hz

/-- **Tate–Nakayama for tori over a local field**: for a local invariant `inv` of `F`, every
torus `T` over `F` has a Tate–Nakayama isomorphism `H¹(F, T) ≃ (X_*(T)_Γ)_tor` with respect to
`inv`. -/
theorem exists_isTateNakayamaMap {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → ClassFieldTheory.Local.RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) :
    ∃ d : TorusH1 F K T ≃* TorusClasses F K T, IsTateNakayamaMap inv T d := by
  cases hinv with
  | nonarchimedean v t hF h0 =>
    let _ := v
    let _ := t
    have _ := hF
    obtain ⟨d, hd⟩ := exists_isTorusClassMap (K := K) T hT
    exact ⟨d, fun i c hc hY ξ lam hlam => IsTorusClassMap.tateNakayama hT hd i c hc hY ξ lam hlam⟩
  | archimedean hF =>
    exact exists_tateNakayama_of_archimedean hF (IsLocalInvariant.archimedean hF)
      (fun y hy => by simp [hy]) T hT

/-- The Tate–Nakayama isomorphism of a torus with respect to a local invariant is unique. -/
theorem IsTateNakayamaMap.unique {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → ClassFieldTheory.Local.RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T.toGrp) {d d' : TorusH1 F K T ≃* TorusClasses F K T}
    (hd : IsTateNakayamaMap inv T d) (hd' : IsTateNakayamaMap inv T d') : d = d' := by
  obtain ⟨N, hN⟩ := KottwitzFields.exists_level (K := K) hT
  let i : Level F K := ⟨N, 1⟩
  obtain ⟨c, hc⟩ := exists_isFundamentalCocycle hinv i
  have hs : d.symm = d'.symm := by
    refine MulEquiv.ext fun x => ?_
    obtain ⟨lam, hlam⟩ := Coinvariants.mk_surjective (torusAction F K T) (toAdd x).val
    obtain ⟨z, hz, hzv, hze⟩ := hd i c hc hN (toAdd x) lam hlam
    obtain ⟨z', hz', hzv', hze'⟩ := hd' i c hc hN (toAdd x) lam hlam
    obtain rfl : z = z' := Subtype.ext (hzv.trans hzv'.symm)
    exact hze.trans hze'.symm
  rw [← d.symm_symm, hs, d'.symm_symm]

/-- The map `f_* : H¹(F, T) → H¹(F, U)` of a homomorphism `f : T → U` sends the class of a
locally constant cocycle `z` to the class of any locally constant cocycle with values
`f(z(σ))`. -/
theorem torusH1Map_lcClass {F K : Type u} [Field F] [Field K] [Algebra F K]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ U)
    (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)))
    (hz : IsLocallyConstant z.val)
    (w : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints U.toGrp (CommAlgCat.of F K)))
    (hw : IsLocallyConstant w.val)
    (h : ∀ σ, w.val σ =
      affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K) (z.val σ)) :
    torusH1Map F K f (lcClass z hz) = lcClass w hw := by
  apply Subtype.ext
  refine Quotient.sound ⟨1, fun σ => ?_⟩
  rw [h σ, inv_one, one_mul, smul_one, mul_one]
  rfl

/-- **Naturality of the Tate–Nakayama isomorphisms**: for a homomorphism of tori `f : T → U`
and `λ ∈ X_*(T)` with torsion coinvariant class `ξ`, if the class of `f ∘ λ` is `ξ_U`, then
`f_*` on `H¹` sends `d_T⁻¹(ξ)` to `d_U⁻¹(ξ_U)`. -/
theorem IsTateNakayamaMap.natural {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → ClassFieldTheory.Local.RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) (f : T ⟶ U)
    {dT : TorusH1 F K T ≃* TorusClasses F K T} {dU : TorusH1 F K U ≃* TorusClasses F K U}
    (hdT : IsTateNakayamaMap inv T dT) (hdU : IsTateNakayamaMap inv U dU)
    (ξ : TorsionCoinvariants (torusAction F K T)) (ξU : TorsionCoinvariants (torusAction F K U))
    (lam : Ylat F K T) (h1 : Coinvariants.mk (torusAction F K T) lam = ξ.val)
    (h2 : Coinvariants.mk (torusAction F K U) (latticeMap f lam) = ξU.val) :
    torusH1Map F K f (dT.symm (ofAdd ξ)) = dU.symm (ofAdd ξU) := by
  obtain ⟨N, hN⟩ := KottwitzFields.exists_level (K := K) hT
  obtain ⟨M, hM⟩ := KottwitzFields.exists_level (K := K) hU
  let i : Level F K := ⟨N ⊓ M, 1⟩
  obtain ⟨c, hc⟩ := exists_isFundamentalCocycle hinv i
  obtain ⟨z, hz, hzv, hze⟩ := hdT i c hc
    (hN.mono (M := N ⊓ M) fun σ hσ => (inf_le_left : N ⊓ M ≤ N) hσ) ξ lam h1
  obtain ⟨w, hw, hwv, hwe⟩ := hdU i c hc
    (hM.mono (M := N ⊓ M) fun σ hσ => (inf_le_right : N ⊓ M ≤ M) hσ) ξU (latticeMap f lam) h2
  rw [hze, hwe]
  refine torusH1Map_lcClass f z hz w hw fun σ => ?_
  rw [hwv, hzv]
  simp only [tateNakayamaCochain, map_prod, affinePointsTarget_cocharacterEval,
    latticeMap_torusAction]

end Langlands.Endoscopy.Rigid
