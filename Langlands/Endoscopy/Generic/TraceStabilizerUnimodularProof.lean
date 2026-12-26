import Langlands.Endoscopy.Generic.TraceStabilizerUnimodular
import Langlands.Endoscopy.Generic.RadicalUnimodularProof
import Langlands.Endoscopy.Generic.IsometryChartProof
import Langlands.Analysis.Local.ModularCharacterTriviality
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Simultaneous isometries and stabilizer volumes -/

noncomputable section
open Filter Topology MulAction MeasureTheory
namespace Langlands.Endoscopy.Generic
universe g
namespace StabilizerVolume

-- The Cayley chart and trace calculations follow IsometryModulusProof
-- and TraceModulusProof. Here only the stabilizer needs a chart.
section
variable {F : Type} [NontriviallyNormedField F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {V : Type} [NormedAddCommGroup V] [NormedSpace F V] [IsUltrametricDist V]
  [FiniteDimensional F V]
  {A : Type} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
  {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G]

private theorem volume_chart {ι : Type} (b : ι → A) (σ : A →+ A) (ρ : G →* A) (i : V →ₗ[F] A)
    (h1 : σ 1 = 1) (hm : ∀ a c, σ (a * c) = σ c * σ a)
    (hr : IsEmbedding ρ) (hj : Function.Injective i)
    (hρ : ∀ᶠ z in 𝓝 (1 : A), z ∈ Set.range ρ ↔ ∀ j, σ z * b j * z = b j)
    (hi : ∀ v, v ∈ Set.range i ↔ ∀ j, σ v * b j + b j * v = 0) :
    ∃ e : V → G, LocalHaarChart e ∧
      ∀ᶠ y in 𝓝 (0 : V), ρ (e y) * (1 - i y) = 1 + i y ∧ IsUnit (1 - i y) := by
  let : ProperSpace V := FiniteDimensional.proper F V
  let : ProperSpace A := FiniteDimensional.proper F A
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  obtain ⟨e, _, _, he, hc⟩ := isometryChart b σ ρ i.toContinuousLinearMap p.toContinuousLinearMap
    h1 hm hr (fun y => DFunLike.congr_fun hp y) hρ hi
  refine ⟨e, he, hc.and ?_⟩
  exact (continuous_const.sub i.continuous_of_finiteDimensional).continuousAt.preimage_mem_nhds
    (Units.isOpen.mem_nhds (show IsUnit (1 - i 0) by simp))

private theorem second_form {b z X a : A} (hb : IsUnit b) (hz : IsUnit z) (h : a * b * z = b) :
    a * (b * X) * z = b * X ↔ z * X = X * z := by
  have hu : IsUnit (a * b) := (Units.isUnit_mul_units _ hz.unit).mp (show IsUnit (a * b * z) by rwa [h])
  calc
    a * (b * X) * z = b * X ↔ (a * b) * (X * z) = (a * b) * (z * X) := by
      rw [← mul_assoc (a * b) z, h]
      simp only [mul_assoc]
    _ ↔ z * X = X * z := hu.mul_right_inj.trans eq_comm

private theorem second_skew {b y X a : A} (hb : IsUnit b) (h : a * b + b * y = 0) :
    a * (b * X) + b * X * y = 0 ↔ y * X = X * y := by
  rw [← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul, neg_add_eq_zero, mul_assoc, mul_assoc,
    hb.mul_right_inj]

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] in
private theorem cayley_conj (ρ : G →* A) (hr : Function.Injective ρ) (u v w : G) (X Y : A)
    (ha : Y * ρ u = ρ u * X) (hX : ρ v * (1 - X) = 1 + X)
    (hY : ρ w * (1 - Y) = 1 + Y) (h : IsUnit (1 - Y)) : w = u * v * u⁻¹ := by
  apply hr
  apply h.mul_left_inj.mp
  apply ((Group.isUnit u).map ρ).mul_left_inj.mp
  have hsub : (1 - Y) * ρ u = ρ u * (1 - X) := by rw [sub_mul, one_mul, ha, mul_sub, mul_one]
  rw [hY, mul_assoc (ρ _) (1 - Y), hsub, ← mul_assoc, ← map_mul, inv_mul_cancel_right,
    map_mul, mul_assoc, hX, add_mul, one_mul, ha, mul_add, mul_one]

end

section
variable {F : Type} [Field F] {A : Type} [Ring A] [Algebra F A]
  {V : Type} [AddCommGroup V] [Module F V]

private theorem intertwine (tr : A →ₗ[F] F) (hc : ∀ a c, tr (a * c) = tr (c * a))
    {a c u : A} (hu : IsUnit u) (h : a * u = u * c) : tr a = tr c := by
  calc
    tr a = tr (a * u * Ring.inverse u) := by rw [Ring.mul_inverse_cancel_right _ _ hu]
    _ = tr (Ring.inverse u * (u * c)) := by rw [h, hc]
    _ = tr c := by rw [Ring.inverse_mul_cancel_left _ _ hu]

private theorem restrict_trace [CharZero F] (b : A) (σ : A →+ A) (tr : A →ₗ[F] F)
    (hb : IsUnit b) (hm : ∀ a c, σ (a * c) = σ c * σ a)
    (hσ : Function.Involutive σ) (hs : σ b = b ∨ σ b = -b)
    (hc : ∀ a c, tr (a * c) = tr (c * a)) (ht : ∀ a, tr (σ a) = tr a)
    (hn : ∀ a, (∀ c, tr (a * c) = 0) → a = 0)
    (a : A) (ha : σ a * b + b * a = 0)
    (h : ∀ v, σ v * b + b * v = 0 → tr (a * v) = 0) : a = 0 := by
  apply hn a
  intro z
  let w := Ring.inverse b * (σ z * b)
  have hw : b * w = σ z * b := Ring.mul_inverse_cancel_left _ _ hb
  have hw' : σ w * b = b * z := by
    have he := congrArg σ hw
    rw [hm b w, hm (σ z) b, hσ z] at he
    rcases hs with hs | hs
    · rwa [hs] at he
    · simpa only [hs, mul_neg, neg_mul, neg_inj] using he
  have hv : σ (z - w) * b + b * (z - w) = 0 := by
    rw [map_sub, sub_mul, mul_sub, hw', hw]
    abel
  have he : tr (a * w) = - tr (a * z) := by
    calc
      tr (a * w) = tr (σ (a * w)) := (ht _).symm
      _ = tr (z * -a) := by
        apply intertwine tr hc hb
        rw [hm, mul_assoc, eq_neg_of_add_eq_zero_left ha, mul_neg, ← mul_assoc, hw',
          mul_neg z, mul_neg b, mul_assoc]
      _ = -tr (a * z) := by rw [mul_neg, map_neg, hc]
  have hz := h (z - w) hv
  rw [mul_sub, map_sub, he, sub_neg_eq_add, ← two_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

private theorem skew_comm (b : A) (σ : A →+ A) (hm : ∀ a c, σ (a * c) = σ c * σ a)
    {x y : A} (hx : σ x * b + b * x = 0) (hy : σ y * b + b * y = 0) :
    σ (x * y - y * x) * b + b * (x * y - y * x) = 0 := by
  have h (v w : A) (hv : σ v * b + b * v = 0) (hw : σ w * b + b * w = 0) :
      σ (v * w) * b = b * (w * v) := by
    rw [hm, mul_assoc, eq_neg_of_add_eq_zero_left hv, mul_neg, ← mul_assoc,
      eq_neg_of_add_eq_zero_left hw, neg_mul, neg_neg, mul_assoc]
  rw [map_sub, sub_mul, h x y hx hy, h y x hy hx, mul_sub]
  abel

private def form (tr : A →ₗ[F] F) (i : V →ₗ[F] A) : V →ₗ[F] LinearMap.BilinForm F V :=
  LinearMap.mk₂ F (fun x y => tr.comp ((LinearMap.mulLeft F (i x * i y - i y * i x)).comp i))
    (by intros; ext; simp [add_mul, mul_add, sub_mul]; abel)
    (by intros; ext; simp [← smul_sub])
    (by intros; ext; simp [add_mul, mul_add, sub_mul]; abel)
    (by intros; ext; simp [← smul_sub])

private theorem invariant {G : Type*} [Group G] [MulAction G V] (ρ : G →* A)
    (tr : A →ₗ[F] F) (i : V →ₗ[F] A) (hc : ∀ a c, tr (a * c) = tr (c * a))
    (ha : ∀ g y, i (g • y) * ρ g = ρ g * i y) (u : G) (x y z : V) :
    form tr i (u • x) (u • y) (u • z) = form tr i x y z := by
  change tr ((i (u • x) * i (u • y) - i (u • y) * i (u • x)) * i (u • z)) =
    tr ((i x * i y - i y * i x) * i z)
  apply intertwine tr hc ((Group.isUnit u).map ρ)
  have h (a c : V) : i (u • a) * i (u • c) * ρ u = ρ u * (i a * i c) := by
    rw [mul_assoc, ha, ← mul_assoc, ha, mul_assoc]
  rw [mul_assoc, ha, ← mul_assoc, sub_mul, h, h, ← mul_sub, mul_assoc]


end
end StabilizerVolume
open StabilizerVolume

theorem traceStabilizerUnimodular : TraceStabilizerUnimodularStatement := by
  intro F _ _ _ _ V _ _ _ _ A _ _ _ G _ _ _ _ _ _ _ b σ ρ i tr x hb h1 hm hσ hs hc ht hn
    hr hj hρ hi ha S _ _ _ dh _
  let : ProperSpace F := .of_locallyCompactSpace F
  let : IsModuleTopology F V := isModuleTopologyOfFiniteDimensional
  let ω := form tr i
  have halt : (ω x).IsAlt := by
    intro y
    change tr ((i x * i y - i y * i x) * i y) = 0
    rw [sub_mul, map_sub, mul_assoc (i y), hc (i y), sub_self]
  have hk (y : V) : y ∈ LinearMap.ker (ω x) ↔ i y * i x = i x * i y := by
    rw [LinearMap.mem_ker]
    constructor
    · intro hy
      have hi' (v : V) := (hi (i v)).mp ⟨v,rfl⟩
      symm
      apply sub_eq_zero.mp
      apply restrict_trace b σ tr hb hm hσ hs hc ht hn _ (skew_comm b σ hm (hi' x) (hi' y))
      intro v hv
      obtain ⟨z,rfl⟩ := (hi v).mpr hv
      exact DFunLike.congr_fun hy z
    · intro h
      ext z
      change tr ((i x * i y - i y * i x) * i z) = 0
      rw [h, sub_self, zero_mul, map_zero]
  let β : LinearMap.BilinForm F V := LinearMap.mk₂ F (fun y z => tr (i y * i z))
    (by intros; simp [add_mul]) (by intros; simp)
    (by intros; simp [mul_add]) (by intros; simp)
  have hβ : β.Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]
    refine eq_bot_iff.mpr ?_
    intro y hy
    apply hj
    rw [map_zero]
    apply restrict_trace b σ tr hb hm hσ hs hc ht hn _ ((hi (i y)).mp ⟨y,rfl⟩)
    intro v hv
    obtain ⟨z,rfl⟩ := (hi v).mpr hv
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hy) z
  let K := LinearMap.ker (ω x)
  let ρ' := ρ.comp S.subtype
  let i' := i.comp K.subtype
  let B := fun j : Bool => if j then b * i x else b
  have hr' : IsEmbedding ρ' := hr.comp IsEmbedding.subtypeVal
  have hj' : Function.Injective i' := hj.comp Subtype.val_injective
  have hcomm (g : G) : g ∈ S ↔ ρ g * i x = i x * ρ g := by
    rw [← ha, ((Group.isUnit g).map ρ).mul_left_inj, hj.eq_iff]
    rfl
  have hρ' : ∀ᶠ z in 𝓝 (1 : A), z ∈ Set.range ρ' ↔ ∀ j, σ z * B j * z = B j := by
    filter_upwards [hρ] with z hz
    simp only [Bool.forall_bool, B, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨⟨g,hg⟩, rfl⟩
      change σ (ρ g) * b * ρ g = b ∧ σ (ρ g) * (b * i x) * ρ g = b * i x
      have heq : σ (ρ g) * b * ρ g = b := hz.mp ⟨g,rfl⟩
      exact ⟨heq, (second_form hb ((Group.isUnit g).map ρ) heq).mpr ((hcomm g).mp hg)⟩
    · rintro ⟨h,h'⟩
      obtain ⟨g,rfl⟩ := hz.mpr h
      have hg := (hcomm g).mpr ((second_form hb ((Group.isUnit g).map ρ) h).mp h')
      exact ⟨⟨g,hg⟩,rfl⟩
  have hi' : ∀ v, v ∈ Set.range i' ↔ ∀ j, σ v * B j + B j * v = 0 := by
    intro v
    simp only [Bool.forall_bool, B, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨⟨y,hy⟩, rfl⟩
      have heq := (hi (i y)).mp ⟨y,rfl⟩
      exact ⟨heq, (second_skew hb heq).mpr ((hk y).mp hy)⟩
    · rintro ⟨h,h'⟩
      obtain ⟨y,rfl⟩ := (hi v).mpr h
      exact ⟨⟨y,(hk y).mpr ((second_skew hb h).mp h')⟩,rfl⟩
  have hs : IsEmbedding (S.subtype : S → G) := IsEmbedding.subtypeVal
  let : SecondCountableTopology S := hs.secondCountableTopology
  obtain ⟨d,hd,hdc⟩ := volume_chart B σ ρ' i' h1 hm hr' hj' hρ' hi'
  refine ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one ?_ dh
  intro u
  let T := DistribMulAction.toLinearEquiv F V u.val
  have hT (y z : V) : ω x (T y) (T z) = ω x y z := by
    have h := invariant ρ tr i hc ha u.val x y z
    rw [show u.val • x = x from u.property] at h
    exact h
  have hβT (y z : V) : β (T y) (T z) = β y z := by
    change tr (i (u.val • y) * i (u.val • z)) = tr (i y * i z)
    apply intertwine tr hc ((Group.isUnit u.val).map ρ)
    rw [mul_assoc, ha, ← mul_assoc, ha, mul_assoc]
  refine radicalUnimodular β (ω x) T d u hβ halt hβT hT hd ?_
  have hp : K ≤ K.comap T.toLinearMap := by
    intro y hy
    change T y ∈ LinearMap.ker (ω x)
    rw [LinearMap.mem_ker]
    ext z
    obtain ⟨w,rfl⟩ := T.surjective z
    rw [hT]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hy) w
  let R : K →ₗ[F] K := T.toLinearMap.restrict (fun _ hy => hp hy)
  have htR : Tendsto R (𝓝 0) (𝓝 0) := by
    simpa using R.continuous_of_finiteDimensional.continuousAt (x := 0) |>.tendsto
  filter_upwards [hdc, htR.eventually hdc] with y hy hy' z hz
  have he : z = R y := Subtype.ext hz
  subst z
  exact cayley_conj ρ' hr'.injective u (d y) (d (R y)) (i' y) (i' (R y))
    (ha u.val y.val) hy.1 hy'.1 hy'.2

end Langlands.Endoscopy.Generic
