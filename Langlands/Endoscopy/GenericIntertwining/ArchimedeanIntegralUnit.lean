import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegralProduct

/-! # The everywhere regular unit family and the inverse law -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive MeasureTheory Set Langlands.Analysis.Meromorphic
open scoped NNReal Manifold _root_.Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open WeylLift WeylLift.CompactLabel

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {a : WeylLift S P} {b : WeylLift P S}

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _

namespace WeylLift

namespace MeromorphicFamily

/-- The identity family has the whole complex dual as regular set. -/
def unitFamily (σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup) (x : S.ComplexDual) :
    (unitLift S).MeromorphicFamily σ x where
  regular := univ
  op t := Representation.IntertwiningMap.id (Ind S σ t)
  mero := by
    intro F _ L
    change IsMeromorphicOn _ (pictureCoefficient x x
      (fun t : S.ComplexDual => Representation.IntertwiningMap.id (Ind S σ t)) F L) univ
    have he : pictureCoefficient x x
        (fun t : S.ComplexDual => Representation.IntertwiningMap.id (Ind S σ t)) F L =
        fun _ => L (S.normalizedInductionEmbed σ x F) := by
      funext t
      simp only [pictureCoefficient, inPicture_apply, Representation.IntertwiningMap.id_apply,
        flatTransport_trans, flatTransport_self]
      rfl
    rw [he]
    exact isMeromorphicOn_const _

variable {x : S.ComplexDual}

theorem unitFamily_regular : (unitFamily σ x).RegularOnImaginary where
  mem t _ := mem_univ t
  continuous t _ := @continuous_id _ (S.smoothInductionTopology σ t)

theorem unitFamily_smooth : (unitFamily σ x).SmoothHolomorphic := by
  intro F L _
  change DifferentiableOn ℂ (smoothPictureCoefficient x x
    (fun t : S.ComplexDual => Representation.IntertwiningMap.id (Ind S σ t)) F L) univ
  refine (differentiableOn_const (c := L F)).congr ?_
  intro t _
  simp only [smoothPictureCoefficient, inPicture_apply, Representation.IntertwiningMap.id_apply,
    flatTransport_trans, flatTransport_self]
  rfl

end MeromorphicFamily

namespace IntegralData

open MeromorphicFamily

variable {K : (unitLift S).IntegralData} {x : S.ComplexDual}
  {C : (unitLift S).MeromorphicFamily σ x}

/-- An integral realization which acts by the identity on its own domain
admits the full unit family as another realization. -/
theorem normalizes_unit (hc : K.Normalizes C)
    (h : ∀ t ∈ C.regular, C.op t = Representation.IntertwiningMap.id (Ind S σ t)) :
    K.Normalizes (unitFamily σ x) := by
  obtain ⟨_, J, hJ⟩ := hc
  refine ⟨unitFamily_smooth, J, unitFamily_regular, Agrees.trans ?_ hJ.agrees⟩
  rintro t ⟨-, ht⟩ F _
  rw [h t ht]
  rfl

theorem unit_op (hu : σ.IsUnitary) (hK : K.Normalizes (unitFamily σ x))
    (hc : K.Normalizes C) {t : S.ComplexDual} (ht : t ∈ C.regular) :
    C.op t = Representation.IntertwiningMap.id (Ind S σ t) :=
  K.unique hc hK hu ht (mem_univ _)

/-- The second integral undoes the first on their common regular set.
The return lift may differ from the inverse by a right defect. -/
structure InverseLaw (σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup)
    (I : a.IntegralData) (J : b.IntegralData) : Prop where
  first : ∃ A : a.MeromorphicFamily σ 0, I.Normalizes A
  second : ∃ B : b.MeromorphicFamily (a.act σ) (a.parameter 0), J.Normalizes B
  inverse : ∀ {A : a.MeromorphicFamily σ 0}
    {B : b.MeromorphicFamily (a.act σ) (a.parameter 0)}, I.Normalizes A → J.Normalizes B →
    ∀ t ∈ A.regular, a.parameter t ∈ B.regular → ∀ F : S.normalizedInductionSmooth σ t,
      (B.op (a.parameter t) (A.op t F)).val = F.val

variable {I : a.IntegralData} {J : b.IntegralData}

theorem ProductLaw.inverseLaw (h : ProductLaw σ I J K)
    (hK : K.Normalizes (unitFamily σ 0)) : InverseLaw σ I J := by
  refine ⟨h.first, h.second, ?_⟩
  intro A B hA hB t ht ht' F
  exact (h.product hA hB hK t ht ht' (mem_univ _) F).symm

theorem InverseLaw.imaginary (h : InverseLaw σ I J)
    {A : a.MeromorphicFamily σ 0} {B : b.MeromorphicFamily (a.act σ) (a.parameter 0)}
    (hA : I.Normalizes A) (hB : J.Normalizes B) {t : S.ComplexDual}
    (ht : ∀ X, (t X).re = 0) (F : S.normalizedInductionSmooth σ t) :
    (B.op (a.parameter t) (A.op t F)).val = F.val :=
  h.inverse hA hB t (hA.regular.mem t ht) (hB.regular.mem _ (fun X => ht (a.split X))) F

end IntegralData
end WeylLift

namespace RootSpectrum

variable (D : RootSpectrum S) (B : RootBases S) {r : ℝ≥0} (hr : r ≠ 0)
  (hi : σ.IsIrreducible) (hu : σ.IsUnitary)
  (hc : B.CartanPaired) (ht : D.TraceAxes) (tests : D.WallTests B r σ)

include hr hi hu hc ht tests

theorem normalizes_unit {K : (unitLift S).IntegralData}
    (hK : K.Matches (B.rootVolume r (unitLift S) (unitLift S)) (fun _ => 1)) :
    K.Normalizes (MeromorphicFamily.unitFamily σ 0) := by
  have H := D.system_of_tests B hr hi hu hc ht tests
  obtain ⟨N, hN⟩ := D.exists_smooth hr hi hu B hc ht tests
  have he : (fun _ : S.ComplexDual => (1 : ℂ)) =
      D.multiplier.scalar (baseLabel S) (baseLabel S) :=
    funext fun t => (D.scalar_one (baseLabel S) (baseLabel S) rfl t).symm
  rw [he] at hK
  refine IntegralData.normalizes_unit (hK.normalizes
    (hN.atCompactLift (unitLift S) (baseLabel S).compact)) ?_
  intro t ht'
  erw [N.atCompactLift_domain] at ht'
  erw [N.atCompactLift_op]
  exact N.identity H (baseLabel S) ht'

theorem inverseLaw (ha : a.rep ∈ R.maximalCompact) (hb : b.rep ∈ R.maximalCompact)
    (e : RightDefect σ (a.inverseLift.ratio b) (unitLift S))
    {I : a.IntegralData} {J : b.IntegralData}
    (f : EntireFactor S) (g : EntireFactor P)
    (hI : I.Matches (B.rootVolume r a a)
      (fun t => (f.val t : ℂ) * D.multiplier.scalar (baseLabel S) (atLift a ha) t))
    (hJ : J.Matches (B.rootVolume r (a.inverseLift.ratio b) b)
      (fun t => (g.val t : ℂ) * D.multiplier.scalar (atLift a ha) ((atLift a ha).follow b hb) t))
    (he : ∀ t, f.val t * g.val (a.parameter t) = e.scalar) :
    IntegralData.InverseLaw σ I J := by
  let K := IntegralData.ofRoot B hr (unitLift S) (unitLift S)
    (isMeromorphicOn_const (E := S.ComplexDual) (1 : ℂ))
  have hK : K.Matches (B.rootVolume r (unitLift S) (unitLift S)) (fun _ => 1) :=
    K.matches_self
  refine IntegralData.ProductLaw.inverseLaw ?_ (D.normalizes_unit B hr hi hu hc ht tests hK)
  refine D.productLaw B hr hi hu hc ht tests ha hb (baseLabel S).compact e f g
    (EntireFactor.const S 1) hI hJ ?_ ?_
  · have hd : (fun t => (↑(1 : ℂˣ) : ℂ) * D.multiplier.scalar (baseLabel S) (baseLabel S) t) =
        (fun _ : S.ComplexDual => (1 : ℂ)) := by
      funext t
      rw [Units.val_one, one_mul, D.scalar_one _ _ rfl]
    rw [← hd] at hK
    exact hK
  · intro t
    exact (he t).trans (one_mul e.scalar).symm

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
