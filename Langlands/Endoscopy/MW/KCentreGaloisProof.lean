import Langlands.Endoscopy.MW.KCentreGalois
import Langlands.Endoscopy.MW.CentreGaloisProof
import Langlands.Endoscopy.MW.KCentreProof

/-! # Galois descent of the frame comparison of central classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer GaloisPointComparison

namespace CentralFibre
open private points_match points_inner points_trans from Langlands.Endoscopy.MW.CentralTransportProof

section
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  {p : SplitPinning G} {q : SplitPinning H} {α : G ≅ G} {β : H ≅ H}
  {E : G ≅ H} {s : rationalPoints H} {σ : k ≃+* k}
  {f : MulAut (rationalPoints G)} {h : MulAut (rationalPoints H)}
  {v : rationalPoints G} {w : rationalPoints H}

/-- A frame comparison with inner descent intertwines any two corrected actions. -/
theorem Carries.equivariant {c : Centre p α → Centre q β} (hc : Carries p q α β E s c)
    (hE : α ≪≫ E = E ≪≫ adjointAt β s) (u : rationalPoints H)
    (hf : ∀ x, rationalPoints.mapEquiv E (f x) = u * h (rationalPoints.mapEquiv E x) * u⁻¹)
    (hs : s * rationalPoints.mapEquiv β u = u * h s)
    (ht : ∀ x, h (rationalPoints.mapEquiv β x) = rationalPoints.mapEquiv β (h x))
    (hv : SemiPin p p σ (f.trans (MulAut.conj v)))
    (hw : SemiPin q q σ (h.trans (MulAut.conj w)))
    {a : Centre p α → Centre p α} {b : Centre q β → Centre q β}
    (ha : Represents p p α α (adjustPoint α v ∘ f) a)
    (hb : Represents q q β β (adjustPoint β w ∘ h) b) : c ∘ a = b ∘ c := by
  obtain ⟨g, hg⟩ := alignment p q E
  have hcg : Represents p q α β (corrected β E s g) c := hc g hg
  obtain ⟨d, hd⟩ := hg
  have hp := hw.pre d
  have hq := hv.post d
  rw [hd] at hp hq
  let z := g * rationalPoints.mapEquiv E v * u * (w * h g)⁻¹
  refine (ha.comp hcg).unique ((hcg.comp hb).adjust hp hq z ?_ ?_)
  · intro x
    simp only [MulEquiv.trans_apply, points_trans, points_inner, MulAut.conj_apply,
      map_mul, map_inv, hf, z]
    group
  · intro x
    have hs' : h s = u⁻¹ * s * rationalPoints.mapEquiv β u := by
      rw [mul_assoc, hs, inv_mul_cancel_left]
    simp only [Function.comp_apply, corrected, adjustPoint, z, map_mul, map_inv,
      hf, ht, points_match hE, hs']
    group

end
end CentralFibre

attribute [local instance] componentAffine componentFiniteType geometricAffine
  SplitPinning.towerAffine SplitPinning.towerFiniteType

namespace KSpace
open CentralFibre
local notation "Ω" => AlgebraicClosure ℝ
local notation "ρ" => rationalConjugate ℝ Ω

private def chart (G : GroupScheme (Spec (CommRingCat.of ℝ))) :
    rationalPoints (geometricGroup G) ≃* (barSpec ℝ ⟶ G.X) :=
  baseChangeBasePointsEquiv (barSpec ℝ).hom G

private theorem chart_galois (G : GroupScheme (Spec (CommRingCat.of ℝ)))
    (σ : Gamma) (x : rationalPoints (geometricGroup G)) :
    chart G (ρ G σ x) = galArrow σ ≫ chart G x :=
  baseChangeCoeffEquiv_rationalConjugate ℝ Ω G σ x

private theorem chart_twist {G : GroupScheme (Spec (CommRingCat.of ℝ))}
    (α : G ≅ G) (x : rationalPoints (geometricGroup G)) :
    chart G (rationalPoints.mapEquiv (geometricTwist α) x) = chart G x ≫ α.hom.hom.hom :=
  baseChangeCoeffEquiv_map ℝ Ω α.hom x

variable (K : KSpace) (i j : K.family.Index)
local notation "Gi" => Component.G (MultipleGroup.component (KSpace.family K) i)
local notation "Gj" => Component.G (MultipleGroup.component (KSpace.family K) j)

/-- The projected frame cocycle as a point of the base change. -/
def framePoint (σ : Gamma) : rationalPoints (geometricGroup Gi) :=
  (chart Gi).symm ((K.family.component i).project (K.frame.u i j σ))

private theorem chart_framePoint (σ : Gamma) :
    chart Gi (K.framePoint i j σ) = (K.family.component i).project (K.frame.u i j σ) :=
  (chart Gi).apply_symm_apply _

private theorem chart_shift : chart Gi (K.shiftPoint i j) = K.maps.shift i j :=
  (chart Gi).apply_symm_apply _

private theorem chart_comparison (x : rationalPoints (geometricGroup Gj)) :
    chart Gi (rationalPoints.mapEquiv (K.comparison i j) x) =
    (K.frame.ψ i j).toFun (𝟙 _) (chart Gj x) := comparison_point (K.frame.ψ i j) x

theorem comparison_point_galois (σ : Gamma) (x : rationalPoints (geometricGroup Gj)) :
    rationalPoints.mapEquiv (K.comparison i j) (ρ Gj σ x) = K.framePoint i j σ *
      ρ Gi σ (rationalPoints.mapEquiv (K.comparison i j) x) * (K.framePoint i j σ)⁻¹ := by
  have h := K.frame.inner i j σ (𝟙 _) (galArrow σ ≫ chart Gj x)
  rw [Category.id_comp, MulAut.conj_apply, Category.id_comp] at h
  have e := (K.frame.ψ i j).naturality (galArrow σ) (𝟙 _) (chart Gj x)
  rw [Category.comp_id] at e
  rw [e] at h
  apply (chart Gi).injective
  have he := (K.chart_comparison i j (ρ Gj σ x)).trans
    (congrArg ((K.frame.ψ i j).toFun (𝟙 _)) (chart_galois Gj σ x))
  have hg := (chart_galois Gi σ (rationalPoints.mapEquiv (K.comparison i j) x)).trans
    (congrArg (fun t => galArrow σ ≫ t) (K.chart_comparison i j x))
  have hu := K.chart_framePoint i j σ
  refine (he.trans h).trans (Eq.symm ?_)
  refine (map_mul (chart Gi) _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact (map_mul (chart Gi) _ _).trans (congrArg₂ (· * ·) hu hg)
  · exact (map_inv (chart Gi) _).trans (congrArg Inv.inv hu)

theorem shift_galois (σ : Gamma) :
    K.shiftPoint i j * rationalPoints.mapEquiv (geometricTwist (K.θ i)) (K.framePoint i j σ) =
    K.framePoint i j σ * ρ Gi σ (K.shiftPoint i j) := by
  apply (chart Gi).injective
  have hu := K.chart_framePoint i j σ
  have hs := K.chart_shift i j
  have ht := (chart_twist (K.θ i) (K.framePoint i j σ)).trans
    (congrArg (fun t => t ≫ (K.θ i).hom.hom.hom) hu)
  have hg := (chart_galois Gi σ (K.shiftPoint i j)).trans
    (congrArg (fun t => galArrow σ ≫ t) hs)
  refine (map_mul (chart Gi) _ _).trans ((congrArg₂ (· * ·) hs ht).trans ?_)
  exact (K.maps.descent i j σ).trans ((map_mul (chart Gi) _ _).trans
    (congrArg₂ (· * ·) hu hg)).symm

theorem centre_equivariant (p : ComponentPin (K.family.component i))
    (q : ComponentPin (K.family.component j))
    {A : Gamma →* Equiv.Perm (K.Centre i p)} {B : Gamma →* Equiv.Perm (K.Centre j q)}
    {c : K.Centre j q → K.Centre i p} (hA : K.CentreAction i p A) (hB : K.CentreAction j q B)
    (hc : K.CarriesCentre i j p q c) (σ : Gamma) (x : K.Centre j q) :
    c (B σ x) = A σ (c x) := by
  obtain ⟨v, hv⟩ := exists_correction q.toSplitPinning σ
  obtain ⟨w, hw⟩ := exists_correction p.toSplitPinning σ
  unfold CarriesCentre at hc
  exact congrFun (hc.equivariant (K.comparison_twist i j) (K.framePoint i j σ)
    (K.comparison_point_galois i j σ) (K.shift_galois i j σ) (conjugate_twist (K.θ i) σ)
    hv hw (hB σ v hv) (hA σ w hw)) x

end KSpace

theorem kCentreGalois : KCentreGaloisStatement := by
  intro K i p
  refine ⟨(centreGalois p.toSplitPinning (K.θ i)).2.2, ?_⟩
  intro j q A B c hA hB hc
  have h := K.centre_equivariant i j p q hA hB hc
  refine ⟨h, c.subtypeEquiv ?_, fun _ => rfl⟩
  intro x
  constructor
  · intro hx σ
    rw [← h, hx]
  · intro hx σ
    exact c.injective ((h σ x).trans (hx σ))

end Langlands.Endoscopy.MW
