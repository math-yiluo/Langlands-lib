import Langlands.Endoscopy.Weighted.ReferenceIntegralTransport
import Langlands.Endoscopy.Weighted.DiagramWallBase

/-! # Fundamental weights from the normalized period evaluations -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal AbsoluteTorus Multiplicative DiagramRootSymmetry.AdjacentChamber
open scoped Classical Matrix
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000

variable {I M N : Type} [AddCommGroup M] [AddCommGroup N] {Q : RootDatum I M N}
  {Γ : Type} [Group Γ] {U V A B R S : Type*} [CommGroup U] [CommGroup V]
  [CommGroup A] [CommGroup B] [CommGroup R] [CommGroup S]
  {X : TorusComplex Γ U V} {L : TorusComplex Γ A B} {Y : TorusComplex Γ R S} {p : L.Map Y}

namespace AbsoluteTorus
variable {H : Type} [CommGroup H] (Z : AbsoluteTorus Q X H)

theorem simple_values (b : Q.Base) (f : b.support → H) :
    ∃ v : V, ∀ i : b.support, Z.root i.val v = f i := by
  let e := simpleCoordinates b (fun i : b.support => i.val) f
  refine ⟨Z.ad.symm e,fun i => ?_⟩
  change Z.ad (Z.ad.symm e) (ofAdd (Q.rootSpanMem ℤ i.val)) = _
  rw [MulEquiv.apply_symm_apply]
  exact simpleCoordinates_apply b Subtype.val_injective (fun j => j.property) f i

variable [Fintype I] (b : Q.flip.Base)

omit [Fintype I] in
theorem Cover.kernel_pow (q : Z.Cover) {t : b.support → H} (h : Z.simpleProduct b t = 1)
    (i : b.support) : t i ^ (simplePairing b).det.natAbs = 1 := by
  let C := simplePairing b
  have he : matrixPower C t = 1 := by
    funext j
    rw [← q.project_simple b,h,map_one,map_one,Pi.one_apply]
  have hu : matrixPower C.adjugate (matrixPower C t) i = 1 := by
    rw [he]
    simp [matrixPower]
  rw [matrixPower_mul,Matrix.adjugate_mul,matrixPower_smul] at hu
  change t i ^ C.det.natAbs = 1
  have hp (m : ℤ) (hm : t i ^ m = 1) : t i ^ m.natAbs = 1 := by
    cases m with
    | ofNat n => simpa using hm
    | negSucc n => simpa using congrArg Inv.inv hm
  exact hp C.det hu

def weights_of_kernel (q : Z.Cover) (h : ∀ t, Z.simpleProduct b t = 1 → t = 1) : Z.Weights b := by
  have hi : Function.Injective (Z.simpleProduct b) := fun x y he =>
    div_eq_one.mp (h (x / y) (by rw [map_div,he,div_self']))
  let e := MulEquiv.ofBijective (Z.simpleProduct b) ⟨hi,q.simple_surjective b⟩
  refine ⟨fun j => (Pi.evalMonoidHom (fun _ => H) j).comp e.symm.toMonoidHom,?_⟩
  intro j k t
  let x : b.support → H := fun i => if k = i then t else 1
  have he : e x = Z.coroot k.val t := by
    change Z.simpleProduct b x = _
    rw [simpleProduct_apply,Finset.prod_eq_single_of_mem k (Finset.mem_univ _)]
    · simp [x]
    · intro i _ hik
      simp [x,Ne.symm hik]
  change e.symm (Z.coroot k.val t) j = _
  rw [← he,MulEquiv.symm_apply_apply]

end AbsoluteTorus

variable {F K : Type} [CommGroup F] [Field K] {w : F →* ℂˣ}
  {χ : w.ker →* Kˣ →* Kˣ} [MulDistribMulAction Γ Kˣ]
  {E : TorusLogCup X p Kˣ} (C : PeriodChart Q E χ) (b : Q.Base)
  (c : PhaseCoordinates w) (hc : χ c.period = MonoidHom.id Kˣ)

include hc in
theorem PhaseCoordinates.trivial_of_primitive {n : ℕ} (hn : n ≠ 0) {ζ : Kˣ}
    (hz : IsPrimitiveRoot ζ n) (a : F) (h : a ^ n ∈ w.ker)
    (he : χ ⟨a ^ n,h⟩ ζ = 1) : w a = 1 := by
  let v : w.ker := ⟨a ^ n,h⟩
  obtain ⟨k,hk⟩ := c.logs.integral _ v.property
  have hv : v = c.period ^ k := by
    apply Subtype.ext
    apply c.coord.injective
    apply toAdd.injective
    rw [c.period_power]
    exact hk
  change χ v ζ = 1 at he
  rw [hv,map_zpow,hc,MonoidHom.zpow_apply,MonoidHom.id_apply] at he
  obtain ⟨r,hr⟩ := (hz.zpow_eq_one_iff_dvd k).mp he
  have ha : a = c.period.val ^ r := by
    apply c.logs.injective (n : ℤ) (by exact_mod_cast hn)
    change a ^ (n : ℤ) = (c.period.val ^ r) ^ (n : ℤ)
    rw [zpow_natCast,← zpow_mul,mul_comm,← hr]
    exact congrArg Subtype.val hv
  rw [ha,map_zpow,show w c.period.val = 1 from c.period.property,one_zpow]

namespace PeriodChart
variable [Fintype I]

/-- The left evaluation on the period dual to a simple coroot supplies
its fundamental weight. -/
def geometricWeights (hc : χ c.period = MonoidHom.id Kˣ) : C.geo.Weights b.flip := by
  have h (i : b.flip.support) : ∃ a : p.f₁.ker, ∀ j : b.flip.support,
      C.ex.rootPeriod j.val a = if j = i then c.period else 1 := by
    let f : b.flip.support → w.ker := fun j => if j = i then c.period else 1
    obtain ⟨v,hv⟩ := C.logs.simple_values b.flip (fun j => (f j).val)
    have he : p.f₁ v = 1 := by
      apply simple_ext (Q := Q.flip) b C.dual
      intro j
      erw [C.ex.root,hv j,map_one]
      exact (f j).property
    exact ⟨⟨v,he⟩,fun j => Subtype.ext (hv j)⟩
  refine ⟨fun i => E.left (h i).choose,?_⟩
  intro i j t
  rw [C.ev.left,(h i).choose_spec]
  split <;> simp [hc]

omit [Fintype I] in
theorem test_period {n : ℕ} {ζ : Kˣ} (hz : ζ ^ n = 1) (a : b.support → F)
    (h : C.dual.simpleProduct b (fun i => w (a i)) = 1)
    (ha : ∀ i, a i ^ n ∈ w.ker) (i : b.support) : χ ⟨a i ^ n,ha i⟩ ζ = 1 := by
  let f : b.support → Kˣ := fun j => if j = i then ζ else 1
  obtain ⟨v,hv⟩ := C.geo.simple_values b f
  have hn : v ^ n = 1 := by
    apply simple_ext b.flip C.geo
    intro j
    erw [map_pow,hv j,map_one]
    simp only [f]
    split <;> simp [hz]
  let u : p.f₀.ker := ⟨C.logs.simpleProduct b a, by
    exact (C.ex.simple (Q := Q.flip) b a).trans h⟩
  let t : b.support → w.ker := fun j => ⟨a j ^ n,ha j⟩
  have hu : u ^ n = ∏ j : b.support, C.ex.corootPeriod j.val (t j) := by
    apply Subtype.ext
    change (C.logs.simpleProduct b a) ^ n = p.f₀.ker.subtype (∏ j : b.support,
      C.ex.corootPeriod j.val (t j))
    rw [← map_pow,map_prod]
    rfl
  have he : E.right (u ^ n) v = 1 := by
    rw [map_pow,MonoidHom.pow_apply,← map_pow,hn,map_one]
  rw [hu,map_prod,MonoidHom.finsetProd_apply,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)] at he
  · rw [C.ev.right,hv,show f i = ζ by simp [f]] at he
    exact he
  · intro j _ hj
    rw [C.ev.right,hv,show f j = 1 by simp [f,hj],map_one]

variable [IsAlgClosed K] [CharZero K]

/-- Testing periods on torsion in the geometric adjoint torus rules out
any extra kernel on the simple dual coroot coordinates. -/
def dualWeights (q : C.dual.Cover) (hc : χ c.period = MonoidHom.id Kˣ) : C.dual.Weights b := by
  apply weights_of_kernel (Q := Q.flip) C.dual b q
  intro t ht
  let n := (simplePairing (Q := Q.flip) b).det.natAbs
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr (simplePairing_det (Q := Q.flip) b)
  let : NeZero (n : K) := ⟨by exact_mod_cast hn⟩
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  let ζ : Kˣ := (hξ.isUnit hn).unit
  have hz : IsPrimitiveRoot ζ n := by
    rw [← IsPrimitiveRoot.coe_units_iff]
    simpa only [ζ,IsUnit.unit_spec] using hξ
  have hw : Function.Surjective w := by
    intro z
    obtain ⟨x,hx⟩ := LatticeExponential.phase_surjective (Additive.ofMul z)
    exact ⟨c.coord.symm (ofAdd x),by
      rw [c.phase_eq,MulEquiv.apply_symm_apply]
      exact congrArg Additive.toMul hx⟩
  choose a ha using fun i => hw (t i)
  have he (i : b.support) : a i ^ n ∈ w.ker := by
    rw [MonoidHom.mem_ker,map_pow,ha]
    exact AbsoluteTorus.Cover.kernel_pow (Q := Q.flip) C.dual b q ht i
  have hk : C.dual.simpleProduct b (fun i => w (a i)) = 1 := by
    rw [funext ha]
    exact ht
  funext i
  exact (ha i).symm.trans (c.trivial_of_primitive hc hn hz (a i) (he i)
    (C.test_period b hz.pow_eq_one a hk he i))

end PeriodChart
end Langlands.Endoscopy.Weighted.WeylCup

namespace Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning.ArithmeticPinning
open WeylCup
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {R : MatchedRoots F} [Normal F R.K] [Algebra R.K (SeparableClosure F)]
  [IsScalarTower F R.K (SeparableClosure F)] [Fintype R.D.I] [Fintype R.G.I]
  {E : MatchedPinning R} [MulDistribMulAction E.W (SeparableClosure F)ˣ]
  (D : E.ArithmeticPinning)
attribute [local instance] ArithmeticPinning.grp ArithmeticPinning.gM ArithmeticPinning.gN
  ArithmeticPinning.gM' ArithmeticPinning.gN' ArithmeticPinning.gA ArithmeticPinning.gB
  ArithmeticPinning.gF ArithmeticPinning.coeff
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

/-- The normalized scalar period recovers both families of weights. -/
def weights (c : PhaseCoordinates D.w₂) (hc : D.tori.χ₀ c.period = MonoidHom.id (SeparableClosure F)ˣ) :
    D.periods.geo.Weights R.D.base.flip × D.periods.dual.Weights R.D.base :=
  ⟨D.periods.geometricWeights R.D.base c hc,D.periods.dualWeights R.D.base c D.dualCover hc⟩

/-- Construct the reference using the model, the dual root actions and
the normalized period, with no separate fundamental weights supplied. -/
def IntegralReference.ofTori (l : D.Lengths) (c : PhaseCoordinates D.w₂)
    (hc : D.tori.χ₀ c.period = MonoidHom.id (SeparableClosure F)ˣ)
    (A : WordPair.IntegralChart D.periods R.D.base) (B : A.Model D.p)
    (dual : WordPair.DualInertia D.weil D.periods R.D.base) : D.IntegralReference :=
  IntegralReference.ofModel D l c hc A B dual (D.weights c hc).2

end Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning.ArithmeticPinning
