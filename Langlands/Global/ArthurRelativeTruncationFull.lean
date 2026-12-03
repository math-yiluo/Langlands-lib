import Langlands.Global.ArthurTruncationFixedPoint
import Langlands.Global.ArthurTruncationCuspidal

/-! # The relative truncation for the full parabolic is Arthur's truncation

Arthur 2005, p.73: the relative truncation operator `Λ^{T,P}` for `P = G` is the truncation
operator `Λ^T`. For the full set of simple roots the rational points `P(F)` are all of `G(F)`
(`parabolicRationalSubgroup_full_eq_top`), so the cosets `Q(F) \ P(F)` in the definition of
`Λ^{T,P}` are the cosets `Q(F) \ G(F)` in the definition of `Λ^T`.

* `ArthurTruncation.tsum_relativeCosets_full`: the two sums over cosets agree term by term.
* `ArthurTruncation.relativeTruncation_simpleFinset`: `Λ^{T,G} φ = Λ^T φ` for a left
  `G(F)`-invariant `φ`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

namespace ArthurTruncation

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

omit [IsAffine G.X.left] in
include hν in
/-- For the full parabolic `P = G`, the summand of `Λ^{T,P}` for `Q` (a sum over `Q(F) \ P(F)`)
is the summand of `Λ^T` for `Q` (a sum over `Q(F) \ G(F)`). The relative cosets are identified
with the absolute ones because `P(F) = G(F)`, and the summand depends only on the coset. -/
theorem tsum_relativeCosets_full {S JP : Set (characterLattice T)}
    (hS : S ⊆ simpleRelativeRoots i ν) (hJP : JP = simpleRelativeRoots i ν) (Tp : V T)
    (φ : AdelicGroupPoints F G → ℂ) (hφ : ∀ r ∈ rationalSubgroup F G, ∀ x, φ (r * x) = φ x)
    (x : AdelicGroupPoints F G) :
    (∑' c : RelativeCosets (F := F) (i := i) (ν := ν) S JP,
        constantTerm F i ν S φ
            ((((Quotient.out c : parabolicRationalSubgroup F (Standard.parabolicHom i ν JP)) :
                rationalSubgroup F G) : AdelicGroupPoints F G) * x) *
          (ArthurRelative.tauHat hG hi ν D S JP
            (height hi hK hρ ((((Quotient.out c : parabolicRationalSubgroup F
              (Standard.parabolicHom i ν JP)) : rationalSubgroup F G) :
                AdelicGroupPoints F G) * x) - Tp) : ℂ)) =
      ∑' c : ParabolicRationalCosets F (Standard.parabolicHom i ν S),
        constantTerm F i ν S φ
            (((Quotient.out c : rationalSubgroup F G) : AdelicGroupPoints F G) * x) *
          (ArthurRelative.tauHat hG hi ν D S (simpleRelativeRoots i ν)
            (height hi hK hρ (((Quotient.out c : rationalSubgroup F G) :
              AdelicGroupPoints F G) * x) - Tp) : ℂ) := by
  subst hJP
  let g : AdelicGroupPoints F G → ℂ := fun y =>
    constantTerm F i ν S φ y *
      (ArthurRelative.tauHat hG hi ν D S (simpleRelativeRoots i ν) (height hi hK hρ y - Tp) : ℂ)
  let Q := parabolicRationalSubgroup F (Standard.parabolicHom i ν S)
  let P := parabolicRationalSubgroup F (Standard.parabolicHom i ν (simpleRelativeRoots i ν))
  have htop : P = ⊤ := parabolicRationalSubgroup_full_eq_top hG hi hν
  let e₀ : P ≃ rationalSubgroup F G :=
    { toFun := fun a => a.1
      invFun := fun r => ⟨r, by rw [htop]; exact Subgroup.mem_top r⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E : RelativeCosets (F := F) (i := i) (ν := ν) S (simpleRelativeRoots i ν) ≃
      ParabolicRationalCosets F (Standard.parabolicHom i ν S) :=
    Quotient.congr e₀ fun a b => by
      change QuotientGroup.rightRel (Q.subgroupOf P) a b ↔
        QuotientGroup.rightRel Q (e₀ a) (e₀ b)
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf]
      rfl
  have hinv (r : rationalSubgroup F G) (hr : r ∈ Q) (y : AdelicGroupPoints F G) :
      g ((r : AdelicGroupPoints F G) * y) = g y :=
    Idempotence.truncationKernel_parabolicRational_mul hG hi hν D hK hρ hS Tp φ hφ
      ⟨r, hr, rfl⟩ y
  rw [← E.tsum_eq]
  refine tsum_congr fun c => ?_
  change g (((e₀ (Quotient.out c) : rationalSubgroup F G) : AdelicGroupPoints F G) * x) =
    g (((Quotient.out (E c) : rationalSubgroup F G) : AdelicGroupPoints F G) * x)
  have hE : E c = Quotient.mk _ (e₀ (Quotient.out c)) := by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  have hrel : QuotientGroup.rightRel Q (Quotient.out (E c)) (e₀ (Quotient.out c)) := by
    rw [hE]
    exact Quotient.mk_out _
  rw [QuotientGroup.rightRel_apply] at hrel
  have key : ((e₀ (Quotient.out c) : rationalSubgroup F G) : AdelicGroupPoints F G) =
      ((e₀ (Quotient.out c) * (Quotient.out (E c))⁻¹ : rationalSubgroup F G) :
          AdelicGroupPoints F G) *
        ((Quotient.out (E c) : rationalSubgroup F G) : AdelicGroupPoints F G) := by
    rw [← Subgroup.coe_mul, inv_mul_cancel_right]
  rw [key, mul_assoc, hinv _ hrel]

omit [IsAffine G.X.left] in
include hν in
/-- **The relative truncation for `P = G` is Arthur's truncation.** For a left
`G(F)`-invariant `φ`, `Λ^{T,G} φ = Λ^T φ` (Arthur 2005, p.73: `Λ^{T,P}` for `P = G` is `Λ^T`). -/
theorem relativeTruncation_simpleFinset (Tp : V T) (φ : AdelicGroupPoints F G → ℂ)
    (hφ : ∀ r ∈ rationalSubgroup F G, ∀ x, φ (r * x) = φ x) (x : AdelicGroupPoints F G) :
    relativeTruncation hG hi D hK hρ (simpleFinset ν hG hi) Tp φ x =
      truncation hG hi D hK hρ Tp φ x := by
  have hroots : ((simpleFinset ν hG hi : Finset (characterLattice T)) :
      Set (characterLattice T)) = simpleRelativeRoots i ν := by
    ext α
    exact mem_simpleFinset hG hi
  unfold relativeTruncation truncation
  refine Finset.sum_congr rfl fun S hS => congrArg (_ * ·) ?_
  have hS' : (S : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν := fun _ hb => by
    simpa only [mem_simpleFinset] using Finset.mem_powerset.mp hS hb
  exact tsum_relativeCosets_full hG hi hν D hK hρ hS' hroots Tp φ hφ x

end ArthurTruncation

end Langlands.Global
