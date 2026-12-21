import Langlands.Representation.Aubert.General.OrbitTranspose
import Langlands.Representation.Aubert.General.BlockAssembly
import Langlands.Representation.Aubert.FiniteProductCoinvariants

/-! # Transposition of forms on homogeneous degrees of the Aubert complex -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open CategoryTheory MeasureTheory
universe uI uG uV

namespace Langlands.SmoothRep

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {I : Type uI} [Fintype I] [DecidableEq I]
  (A : I → SmoothRep.{0,uG,max uI uV} ℂ G) {B : SmoothRep.{0,uG,max uI uV} ℂ G}

/-- Inclusion of a single factor of a finite product. -/
def finiteProductInclusion (i : I) : A i ⟶ finiteProductObject A := ofHom {
  toLinearMap := LinearMap.single ℂ (fun j => A j) i
  isIntertwining' g := LinearMap.ext fun x =>
    (Aubert.FiniteProduct.representation_single (fun j => (A j).representation) g i x).symm }

/-- Combine maps from individual factors by finite summation. -/
def finiteProductDesc (f : ∀ i, A i ⟶ B) : finiteProductObject A ⟶ B := ofHom {
  toLinearMap := LinearMap.lsum ℂ (fun j => A j) ℂ fun i => (hom (f i)).toLinearMap
  isIntertwining' g := by
    apply LinearMap.pi_ext
    intro i x
    let L := LinearMap.lsum ℂ (fun j => A j) ℂ fun j => (hom (f j)).toLinearMap
    change L (Aubert.FiniteProduct.representation (fun j => (A j).representation) g
      (Pi.single i x)) = B.representation g (L (Pi.single i x))
    unfold L
    rw [Aubert.FiniteProduct.representation_single, LinearMap.lsum_piSingle,
      LinearMap.lsum_piSingle]
    exact LinearMap.congr_fun ((hom (f i)).isIntertwining' g) x }

theorem finiteProductInclusion_desc (f : ∀ i, A i ⟶ B) (i : I) :
    finiteProductInclusion A i ≫ finiteProductDesc A f = f i := by
  apply hom_ext'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  exact LinearMap.lsum_piSingle ℂ (fun j => A j) ℂ (fun j => (hom (f j)).toLinearMap) i x

theorem finiteProduct_hom_ext {f g : finiteProductObject A ⟶ B}
    (he : ∀ i, finiteProductInclusion A i ≫ f = finiteProductInclusion A i ≫ g) : f = g := by
  apply hom_ext'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.pi_ext
  intro i x
  exact congrArg (fun t => hom t x) (he i)

end Langlands.SmoothRep

namespace Langlands.Aubert.General.Complex
open SmoothRep Induction

variable {ι : Type uI} [LinearOrder ι] [Fintype ι]
variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
variable (P M U : Finset ι → Subgroup G)
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hc : ∀ s, IsClosed (U s : Set G))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hc s))
variable [∀ s, CompactSpace (LeftQuotient (P s))]
variable {A B : SmoothRep.{0,uG,max uI uG uV} ℂ G} {k : ℕ}

/-- The summands in one homogeneous degree. -/
abbrev summands (X : SmoothRep.{0,uG,max uI uG uV} ℂ G) (k : ℕ)
    (s : {s : Finset ι // s.card = k}) : SmoothRep.{0,uG,max uI uG uV} ℂ G :=
  (inductionJacquetFunctor.{uG,max uI uV} (h s.1) (hc s.1)).obj X

/-- Pairing identity on each summand with a common clopen region. -/
def IsDegreeTranspose (f : degreeObject.{uI,uG,max uI uV} P M U h hc A k ⟶ B.contragredient)
    (g : degreeObject.{uI,uG,max uI uV} P M U h hc B k ⟶ A.contragredient) : Prop :=
  ∀ s : {s : Finset ι // s.card = k}, OrbitTranspose.IsTranspose.{uG,max uI uV} (h s.val) (hc s.val) (hδ s.val)
    (finiteProductInclusion.{uI,uG,max uG uV} (summands.{uI,uG,uV} P M U h hc A k) s ≫ f)
    (finiteProductInclusion.{uI,uG,max uG uV} (summands.{uI,uG,uV} P M U h hc B k) s ≫ g)

theorem IsDegreeTranspose.symm {f : degreeObject.{uI,uG,max uI uV} P M U h hc A k ⟶ B.contragredient}
    {g : degreeObject.{uI,uG,max uI uV} P M U h hc B k ⟶ A.contragredient}
    (e : IsDegreeTranspose.{uI,uG,uV} P M U h hc hδ f g) : IsDegreeTranspose.{uI,uG,uV} P M U h hc hδ g f :=
  fun s C y x => (e s C x y).symm

theorem degree_form_ext {f g : degreeObject.{uI,uG,max uI uV} P M U h hc A k ⟶ B.contragredient}
    (he : ∀ s C (x : A) (y : B),
      formValue (finiteProductInclusion.{uI,uG,max uG uV} (summands.{uI,uG,uV} P M U h hc A k) s ≫ f)
        (orbitSection.{uG,max uI uV} (h s.1) (hc s.1) (hδ s.1) A C x) y =
      formValue (finiteProductInclusion.{uI,uG,max uG uV} (summands.{uI,uG,uV} P M U h hc A k) s ≫ g)
        (orbitSection.{uG,max uI uV} (h s.1) (hc s.1) (hδ s.1) A C x) y) : f = g := by
  apply finiteProduct_hom_ext.{uI,uG,max uG uV} (summands.{uI,uG,uV} P M U h hc A k)
  intro s
  exact OrbitTranspose.ext.{uG,max uI uV} (h s.val) (hc s.val) (hδ s.val) (he s)

variable [MeasurableSpace G] (hd : ∀ s, ∃ μ : Measure (⊤ : Subgroup G),
  ∃ E, IsNaturalIntegralDuality.{uG,max uI uG uV} (h s) (hc s) ⊤ μ E)

include hd in
theorem exists_degreeTranspose (f : degreeObject.{uI,uG,max uI uV} P M U h hc A k ⟶ B.contragredient) :
    ∃ g, IsDegreeTranspose.{uI,uG,uV} P M U h hc hδ f g := by
  have hterm (s : {s : Finset ι // s.card = k}) :
      ∃ g : summands.{uI,uG,uV} P M U h hc B k s ⟶ A.contragredient,
        OrbitTranspose.IsTranspose.{uG,max uI uV} (h s.val) (hc s.val) (hδ s.val)
          (finiteProductInclusion.{uI,uG,max uG uV} (summands.{uI,uG,uV} P M U h hc A k) s ≫ f) g := by
    obtain ⟨μ, E, hE⟩ := hd s.1
    exact OrbitTranspose.exists_transpose.{uG,max uI uV} (h s.val) (hc s.val) (hδ s.val) hE _
  choose g hg using hterm
  refine ⟨finiteProductDesc.{uI,uG,max uG uV} (summands.{uI,uG,uV} P M U h hc B k) g, ?_⟩
  intro s
  rw [finiteProductInclusion_desc]
  exact hg s

end Langlands.Aubert.General.Complex
