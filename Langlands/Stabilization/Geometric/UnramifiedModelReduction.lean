import Langlands.Stabilization.Conventions.Hyperspecial
import Langlands.GroupScheme.Rational.QuasiSplitClosurePinningProof
import Langlands.GroupScheme.Rational.LargestSplitBaseChange
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Torus.FiniteGaloisSplitMaximal
import Langlands.GroupScheme.IntegralModel.UnramifiedSmoothDescentProof
import Langlands.GroupScheme.IntegralModel.UnramifiedIntegralPointAction
import Langlands.GroupScheme.Descent.RelativeQuasiSplitDatum
import Langlands.GroupScheme.Descent.ValuationIntegerCover
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof

/-! # Unramified pinnings and descent of reductive models -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.LocalGalois.Separable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

universe u

namespace Langlands.GroupScheme

section Fields

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The torus centralizing a split torus splits over any extension over
which the ambient connected reductive group has a split maximal torus. -/
theorem TorusCentralizerTorusData.isSplitTorus_of_split_extension
    {A : CommGroupScheme (Spec (CommRingCat.of k))} {a : A.toGrp ⟶ G}
    (D : TorusCentralizerTorusData a) (hA : IsSplitTorus A.toGrp)
    (hG : IsConnectedReductive G)
    (hs : HasSplitMaximalTorus ((baseChange (algebraBaseMap k K)).obj G)) :
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj D.torus).toGrp := by
  let H := (baseChange (algebraBaseMap k K)).obj G
  let T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj D.torus
  let j : T.toGrp ⟶ H := (baseChange (algebraBaseMap k K)).map D.inclusion
  have hj : IsMaximalTorus j := D.isMaximalTorus_baseChange K
  have hH : IsConnectedReductive H := connectedReductiveFieldExtensionStatement k K G hG
  let := hH.smooth
  let := hH.isAffineHom
  let := isAffine_of_isAffineHom H.X.hom
  obtain ⟨U, i, hi⟩ := exists_largestSplitSubtorus_of_isClosedSubgroup H T j hj.2.1
  let s : A.toGrp ⟶ D.torus.toGrp := torusCentralizerFactor a D.represents
  have hr : (torusCentralizer (s ≫ D.inclusion)).IsRepresentedBy D.inclusion := by
    rw [show s ≫ D.inclusion = a from torusCentralizerFactor_comp a D.represents]
    exact D.represents
  have hmax : IsMaximalSplitTorus (i ≫ j) :=
    hi.isMaximalSplitTorus_baseChange hA s D.inclusion D.isClosedSubgroup hr
  obtain ⟨V, t, hV, ht⟩ := hs
  obtain ⟨g, e, he⟩ := (maximalSplitTorusConjugacy K H hH).1 U V (i ≫ j) t hmax
    (ht.isMaximalSplitTorus hV)
  have hfull : IsMaximalTorus (i ≫ j) :=
    (IsMaximalTorus.comp_iso_iff (i ≫ j) (H.innerIso g)).mp (he.symm ▸ ht.iso_comp e)
  have : IsIso i := hfull.2.2 T j i hj.1 hj.2.1 rfl
  exact IsSplitTorus.of_iso (asIso i).symm hi.1.1

/-- Pin a quasi-split group equivariantly over a prescribed splitting
extension, which may be infinite. -/
theorem IsQuasiSplit.nonempty_pinning_of_split_extension [IsAffineHom G.X.hom]
    (h : IsQuasiSplit G)
    (hs : HasSplitMaximalTorus ((baseChange (algebraBaseMap k K)).obj G)) :
    Nonempty (GaloisCompatiblePinningData k K G) := by
  let := h.isConnectedReductive.smooth
  obtain ⟨A, a, ha, C, c, hc, hclosed, hC⟩ :=
    h.exists_maximalSplitTorus_with_torusCentralizer dynamicCentralizerReductive parabolicDynamic
  let D : TorusCentralizerTorusData a :=
    { torus := { toGrp := C, comm := hC.isCommMonObj }
      inclusion := c
      isTorus := hC
      isClosedSubgroup := hclosed
      represents := hc }
  exact D.nonempty_galoisCompatiblePinningData_of_isSplitTorus ha.1.1 h.isConnectedReductive
    (D.isSplitTorus_of_split_extension ha.1.1 h.isConnectedReductive hs)

end Fields

open GaloisPointComparison

/-- Existence of a reductive model after passage to the maximal unramified
extension, with integral image stable under the ground-field Galois action. -/
def HasStableUnramifiedModel {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F))) : Prop :=
  ∃ N : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F)
      (baseChanged F (inertiaFixedField F) G),
    IsReductive N.group ∧ ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      ∀ x ∈ N.integralPoints, rationalConjugate F (inertiaFixedField F) G σ x ∈ N.integralPoints

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Galois stability on integral points suffices for descent of reductive models. -/
theorem hasStableUnramifiedModel_iff :
    HasStableUnramifiedModel G ↔ ∃ M : IntegralModel ↥𝒪[F] F G, IsReductive M.group := by
  let : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
    Valuation.HasExtension.instAlgebraInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  constructor
  · rintro ⟨N, hN, hσ⟩
    obtain ⟨M, _, ⟨e⟩⟩ := IntegralModel.unramifiedSmoothModelDescent F G N hN.smooth hσ
    let b := Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F)
    have h := valuationInteger_fpqc (ValuativeRel.valuation F) (fixedFieldValuation F)
    have : Surjective b := h.1
    have : Flat b := h.2.1
    have : QuasiCompact b := h.2.2
    exact ⟨M, IsReductive.of_baseChange b (hN.of_iso e.iso)⟩
  · rintro ⟨M, hM⟩
    exact ⟨M.baseChangeUnramified, hM.baseChange (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F)),
      fun σ g => (M.mem_baseChangeUnramified_integralPoints_rationalConjugate_iff σ g).mpr⟩

end Langlands.GroupScheme

namespace Langlands.Stabilization.Conventions

open Langlands.GroupScheme

/-- Reduce the local model implication to the construction of a Galois-stable
reductive model over the maximal unramified integers in the pinned case. -/
theorem groupUnramified.exists_reductive_model_of_pinned
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (h : groupUnramified G)
    (hp : letI := h.1.isConnectedReductive.isAffineHom
          GaloisCompatiblePinningData F (inertiaFixedField F) G → HasStableUnramifiedModel G) :
    ∃ M : IntegralModel ↥𝒪[F] F G, IsReductive M.group := by
  let := h.1.isConnectedReductive.isAffineHom
  obtain ⟨p⟩ := h.1.nonempty_pinning_of_split_extension (K := inertiaFixedField F) h.2
  exact hasStableUnramifiedModel_iff.mp (hp p)

end Langlands.Stabilization.Conventions
