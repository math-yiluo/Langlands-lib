import Langlands.Endoscopy.CoTempered.FlagQuotients
import Langlands.Endoscopy.GenericIntertwining.AdjacentFrame
import Langlands.Endoscopy.GenericIntertwining.UnramifiedComparison
import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData
import Langlands.LocalFactor.CommonClosureSpectralAnalyticProof

/-! # Entire presentations for the Arthur factors of the flag diagram -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed

open GenericIntertwining
open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureWeilDeligne Langlands.LocalFactor.CommonClosureGammaAnalytic
open Langlands.Endoscopy.LocalFactor
open ClassicalTits ClassicalWeight ArthurNormalization
open scoped Classical
universe u v g w l

namespace ScalarRatio

variable {b : ℕ+} {k : ℕ}
local notation "Λ" => Parameters b k
local notation "ι" => Sum (Fin b.val) (Fin k)

variable {f g₀ : Parameters b k → ℂ}

/-- An entire function with a nonzero value has denominator one. -/
def ofEntire (h : AnalyticOnNhd ℂ f Set.univ) (hn : ∃ z, f z ≠ 0) : ScalarRatio f :=
  ⟨f, 1, h, analyticOnNhd_const, hn, ⟨0,one_ne_zero⟩, fun z _ _ => (div_one (f z)).symm⟩

/-- Interchange the two entire functions. -/
def inv (x : ScalarRatio f) : ScalarRatio (fun z => (f z)⁻¹) where
  num := x.den
  den := x.num
  hn := x.hd
  hd := x.hn
  nz := x.dz
  dz := x.nz
  eq z hn hd := by rw [x.eq z hd hn, inv_div]

private theorem mul_ne (hf : AnalyticOnNhd ℂ f Set.univ) (nf : ∃ z, f z ≠ 0)
    (hg : AnalyticOnNhd ℂ g₀ Set.univ) (ng : ∃ z, g₀ z ≠ 0) :
    ∃ z, (f * g₀) z ≠ 0 := by
  obtain ⟨z,hz⟩ := (isOpen_dense_ne_zero hf nf hg ng).2.nonempty
  exact ⟨z,mul_ne_zero hz.1 hz.2⟩

/-- Multiply the two numerators and the two denominators on their common
nonvanishing set. -/
def mul (x : ScalarRatio f) (y : ScalarRatio g₀) : ScalarRatio (fun z => f z * g₀ z) where
  num := x.num * y.num
  den := x.den * y.den
  hn := x.hn.mul y.hn
  hd := x.hd.mul y.hd
  nz := mul_ne x.hn x.nz y.hn y.nz
  dz := mul_ne x.hd x.dz y.hd y.dz
  eq z hn hd := by
    obtain ⟨nx,ny⟩ := mul_ne_zero_iff.mp hn
    obtain ⟨dx,dy⟩ := mul_ne_zero_iff.mp hd
    rw [x.eq z nx dx,y.eq z ny dy,div_mul_div_comm]
    rfl

/-- Present a finite product, including the empty product. -/
def prod {α : Type*} (S : Finset α) (r : α → Λ → ℂ)
    (h : ∀ a ∈ S, ScalarRatio (r a)) : ScalarRatio (fun z => ∏ a ∈ S, r a z) := by
  apply Classical.choice
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨ofEntire analyticOnNhd_const ⟨0,one_ne_zero⟩⟩
  | @insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    obtain ⟨y⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact ⟨(h a (Finset.mem_insert_self a S)).mul y⟩

private def spectral {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V) (q : ℝ) (hq : 1 < q)
    (hf : AnalyticOnNhd ℂ f Set.univ) (hs : Function.Surjective f) :
    ScalarRatio (fun z => spectralL A q hq (f z)) := by
  let D := spectralReciprocal A q hq
  have hd : AnalyticOnNhd ℂ (fun z => D.denominator (f z)) Set.univ :=
    fun z hz => (D.entire.analyticAt _).comp (hf z hz)
  refine (ofEntire hd ?_).inv
  obtain ⟨w,hw⟩ := D.nonzero
  obtain ⟨z,rfl⟩ := hs w
  exact ⟨z,hw⟩

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- Pull back the Euler reciprocals at the exponent and its translate by one.
Both epsilon factors are entire with values in the units. -/
def rankOne (C : Conventions.{u,v} F E) (A : Pair.{u,v} F E)
    (hA : A.toFiniteRepresentation.IsContinuous) (hf : AnalyticOnNhd ℂ f Set.univ)
    (hs : Function.Surjective f) : ScalarRatio (fun z => rankOneFactor C A hA (f z)) := by
  let ε := conditionalEpsilonValue F C.e C.ε C.hε E C.ψ C.μ.val A hA C.Φ
  have he (t : ℂ) := conditionalEpsilonValue_analyticAt F C.e C.ε C.hε E C.ψ C.μ.val A hA C.Φ t
    (commonClosureSpectralAnalytic F C.e C.ε C.hε E C.ψ C.μ.val _ _)
  let e (g : Λ → ℂ) (hg : AnalyticOnNhd ℂ g Set.univ) :
      ScalarRatio (fun z => (ε (g z) : ℂ)) :=
    ofEntire (fun z hz => (he (g z)).comp (hg z hz)) ⟨0,Units.ne_zero _⟩
  let L (g : Λ → ℂ) (hg : AnalyticOnNhd ℂ g Set.univ) (s : Function.Surjective g) :
      ScalarRatio (fun z => pairL F E A C.Φ (g z)) :=
    spectral _ _ (card_gt_one F E) hg s
  have hs' : Function.Surjective (fun z => 1 + f z) := by
    intro x
    obtain ⟨z,hz⟩ := hs (x - 1)
    refine ⟨z,?_⟩
    change 1 + f z = x
    rw [hz,add_comm,sub_add_cancel]
  unfold rankOneFactor
  simp only [div_eq_mul_inv]
  exact ((L f hf hs).mul (e (fun z => f z + 1 / 2) (hf.add analyticOnNhd_const))).mul
    ((e f hf).mul (L (fun z => 1 + f z) (analyticOnNhd_const.add hf) hs')).inv

variable {n : ℕ}

/-- A block character detecting the weight gives a surjective exponent. -/
def block (C : Conventions.{u,v} F E) (A : Pair.{u,v} F E)
    (hA : A.toFiniteRepresentation.IsContinuous) (wt : ι → Lattice n) (β : Weight n)
    (hw : ∃ i, β (wt i) ≠ 0) :
    ScalarRatio (fun z : Λ => rankOneFactor C A hA (blockExponent wt β z)) := by
  apply rankOne
  · intro z _
    apply Finset.analyticAt_fun_sum
    intro i _
    exact (analyticAt_pi_iff.mp (show AnalyticAt ℂ id z from analyticAt_id) i).mul analyticAt_const
  · obtain ⟨i,hi⟩ := hw
    intro x
    have hn : (β (wt i) : ℂ) ≠ 0 := by exact_mod_cast hi
    refine ⟨fun j => if i = j then x / (β (wt i) : ℂ) else 0, ?_⟩
    simp [blockExponent, ite_mul, div_mul_cancel₀ x hn]

variable {G : Type g} [Group G] [TopologicalSpace G] {η : Type w}
  {std : η → Parabolic G} {M : Subgroup G}
  {t : Kind} {B : Type l} [Field B]

/-- On any subcollection of the chambers, present each Arthur normalizer by
two entire functions, neither identically zero. -/
def frame (hc : ChamberDistance (parabolicsWithLevi std M) (chamberDistance std M))
    (C : Conventions.{u,v} F E) (A : ClassicalTits.Frame t n B G) (L : Levi t n)
    (wt : ι → Lattice n)
    (pair : Weight n → Pair.{u,v} F E)
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (hw : ∀ β ∈ (coroots t n).image (restrict L), β ≠ 0 → ∃ i, β (wt i) ≠ 0)
    {S : Set (LeviParabolic M)} (sub : S ⊆ parabolicsWithLevi std M)
    (P : LeviParabolic M) (hP : P ∈ S) (Q : LeviParabolic M) (hQ : Q ∈ S) :
    ScalarRatio (fun z : Λ => normalizingFactor std M C
      (frameWeightData A L wt pair cont) z P Q) := by
  have ht := separatingLevis_finite hc (sub hP) (sub hQ)
  unfold normalizingFactor rootFactorProduct
  simp only [finprod_mem_eq_finite_toFinset_prod _ ht]
  refine prod _ (fun T z => leviFactor C (frameWeightData A L wt pair cont) z
    T (P.P ⊓ T) (Q.P ⊓ T)) ?_
  intro T _
  refine prod (leviWeights A L T (P.P ⊓ T))
    (fun β z => rankOneFactor C (pair β) (cont β) (blockExponent wt β z)) ?_
  intro β hβ
  apply block
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨hr,⟨x,hx,_,hp⟩,_⟩ := Finset.mem_filter.mp hr
  apply hw _ (Finset.mem_image_of_mem _ hr)
  intro he
  have h := congrFun he x
  change (if x ∈ L.splitCenter then dotProduct r x else 0) = 0 at h
  exact hp.ne' ((ite_eq_left hx).symm.trans h)

end ScalarRatio
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
