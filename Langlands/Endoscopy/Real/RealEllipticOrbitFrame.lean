import Langlands.Endoscopy.Real.RealEllipticCommonFrame
import Langlands.Endoscopy.Real.RealEllipticSpecialOrbit

/-! # A common frame from the asymptotic cone of the full real orbit -/

noncomputable section

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal hiding matrix
open EllipticPlanes EllipticFiltration EllipticKilling EllipticTriple EllipticPosition
  EllipticVector EllipticSpin EllipticWord EllipticToral EllipticCone
  EllipticDescent EllipticSplitting EllipticSingular EllipticExponential EllipticCorner EllipticFrame EllipticAlignment
  EllipticSum EllipticExpansion EllipticWhittakerSum

variable {m : ℕ} [NeZero m] {s : PairSigns m} {d : ℝˣ} {R : ℂ} {e : Chart d s}
  {E : ComplexChart e} {k : Fin m → ℝ} {w : Fin m → ℕ} {D F : Module.Dual ℂ (algebra m)}

/-- A common source based at a single member of the real special orthogonal orbit. -/
def OrbitFrame (d : ℝˣ) (s : PairSigns m) (R : ℂ) (w : Fin m → ℕ)
    (D : Module.Dual ℂ (algebra m)) : Prop :=
  ∃ F ∈ specialOrbit D, ∃ (e' : Chart d s) (E' : ComplexChart e') (g : Spin m)
    (q : cycles (diagram m)), CommonFrame R E' w F g q

private theorem move_columns (hr : R ^ 2 = d.val) (hreal : star R = if Even m then -R else R)
    (hf : F ∈ specialOrbit (differential R E k)) :
    ∃ h : Spin m, Represents F h (cartan fun i => (extend (scaled k) i : ℂ)) ∧
      Columns s (vector m h) := by
  obtain ⟨a,ha,hf⟩ := lift_specialOrbit hf
  obtain ⟨e',E',he,hdet⟩ := realEllipticFrame m d s e E R hr
  obtain ⟨b,hb⟩ := covers m _ (EllipticFrame.isometry hr E') hdet
  have hd := represents realEllipticKilling (realization m) hr hb k
  rw [differential_same R he] at hd
  refine ⟨a⁻¹ * b,fun T => ?_,?_⟩
  · rw [hf, ← mul_smul, mul_inv_cancel_left, hd]
  · rw [map_mul,hb]
    apply (columns hreal E').mul
    intro i j
    rw [← (actions m).real, map_inv, ← pairedTranspose_vector, ha.fixed, pairedTranspose_vector]

theorem align_of_translate (ha : StrictAnti k) (hp : ∀ i, 0 < k i) (hr : R ^ 2 = d.val)
    (hreal : star R = if Even m then -R else R) (hf : F ∈ specialOrbit (differential R E k))
    (hl : InCone (realSymmetry m).onSpin F) :
    s = alternating m ∧ Aligned (vector m) (embed m) simple (realSymmetry m).onSpin
      (diagramSymmetry m).onSpin d s R k F := by
  obtain ⟨h,hd,hc⟩ := move_columns hr hreal hf
  have hw := cartan_dual realEllipticKilling k
  let H := cartan fun i => (extend (scaled k) i : ℂ)
  have heq : F = killingForm ℂ (algebra m) (Complex.I • (h • (-Complex.I • H))) := by
    rw [← scalar (realization m), smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    exact LinearMap.ext (hd.eq realEllipticKilling (realization m))
  have hr' : (realSymmetry m).onLie (h • (-Complex.I • H)) = h • (-Complex.I • H) := by
    have ht := (realization m).mul h (-Complex.I • H)
    rw [hw.initial realEllipticKilling] at ht
    exact matrix_injective (hc.rational (R := vector m h⁻¹) (by rw [← map_mul,mul_inv_cancel,map_one])
      ht.symm ((actions m).realLie _))
  obtain ⟨P,p⟩ := realEllipticTriple m
  have ho := localCover realEllipticCone realEllipticExponential (realization m) (vectorTorus m)
    (actions m) (covers m) p
  have hm := InCone.meets realEllipticKilling (realization m) (vectorTorus m) (actions m) p ho hr' heq hl
  exact ⟨of_meets realEllipticCorner realEllipticKilling (realization m) (vectorTorus m)
    (actions m) ha hp hw hd p hm hc, of_meeting realEllipticAlignment realEllipticKilling
    realEllipticSingular vectorLemmas (vectorData m) (actions m) le_rfl (oppositeCover m)
    ha hp hr hreal hd hc p hm⟩

theorem orbitFrame (ha : StrictAnti w) (hp : ∀ i, 0 < w i) (hr : R ^ 2 = d.val)
    (hreal : star R = if Even m then -R else R) (hl : whittakerCovector m ∈
      asymptoticCone (specialOrbit (differential R E (fun i => (w i : ℝ))))) :
    s = alternating m ∧ OrbitFrame d s R w (differential R E (fun i => (w i : ℝ))) := by
  let k : Fin m → ℝ := fun i => w i
  have ha' : StrictAnti k := fun _ _ h => Nat.cast_lt.mpr (ha h)
  have hp' : ∀ i, 0 < k i := fun i => Nat.cast_pos.mpr (hp i)
  obtain ⟨F,hf,lim⟩ := translate_inCone hl
  obtain ⟨hsgn,hal⟩ := align_of_translate ha' hp' hr hreal hf lim
  obtain ⟨e',E',g,q,hg⟩ := based realEllipticKilling vectorLemmas (vectorData m) (actions m) ha' hp' hal
  refine ⟨hsgn,F,hf,e',E',g,q,hg,?_⟩
  intro t f G δ u hδ hu
  obtain ⟨f',G',ht,hδ'⟩ := EllipticTransport.special_target E' G realEllipticComplexification hδ
  obtain ⟨ha'',hp''⟩ := scaled_order ha' hp'
  refine ⟨f',G',hδ',ht,exists_section realEllipticWeylSum t,fun r =>
    ⟨exists_section realEllipticWeylSum r,EllipticCross.restored ha hp r,?_⟩⟩
  intro c c'
  exact expansion E' G' expansionLemmas realEllipticPairing realEllipticCompound c c'
    (stableWeight w - torusRho m) rfl ha'' hp'' ht hδ' hu

end Langlands.Endoscopy.Real.EllipticClifford
