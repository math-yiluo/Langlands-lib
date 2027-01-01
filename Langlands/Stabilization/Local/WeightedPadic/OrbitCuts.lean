import Langlands.Stabilization.Local.WeightedPadic.OrbitFiber
import Langlands.Stabilization.Local.WeightedPadic.TemperedSectionIntegral
import Langlands.Representation.Induction.CompactSurjectivityProof

/-! # Clopen projections on compact orbit coinvariants -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3000000

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Aubert.General Aubert.General.RepresentedParabolic Generation
open scoped Endoscopy.SimultaneousTransfer.PointInstances InducedSections
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

section Indicator
open Induction
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ H V)

private theorem exists_cut (S : Patch H) (f : CompactFunctions H τ) :
    ∃ t : CompactFunctions H τ, ∀ x,
      eval H τ t.val x = if x ∈ S.s then eval H τ f.val x else 0 := by
  let C := quotientMap H '' S.s
  have he : quotientMap H ⁻¹' C = S.s := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      have h : y * x⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp (Quotient.exact hyx.symm)
      apply (S.left ⟨_, h⟩ x).mp
      simpa using hy
    · exact fun hx => ⟨x, hx, rfl⟩
  have hc : IsClopen C := by
    have h := (isQuotientMap_quotient_mk' (s := QuotientGroup.rightRel H)).isCoinducing
    have hs : IsClopen (quotientMap H ⁻¹' C) := he.symm ▸ S.clopen
    exact ⟨h.isClosed_preimage.mp hs.isClosed, h.isOpen_preimage.mp hs.isOpen⟩
  have hf : IsClopen (quotientSupport H (eval H τ f.val)) :=
    ⟨isClosed_quotientSupport H τ f.val, isOpen_quotientSupport H τ f.val⟩
  refine ⟨compactQuotientCutoff H τ _ (f.property.inter_right hc.isClosed) (hf.inter hc) f, ?_⟩
  intro x
  rw [eval_compactQuotientCutoff, Set.mem_inter_iff]
  have hm : quotientMap H x ∈ C ↔ x ∈ S.s := Set.ext_iff.mp he x
  have hn : quotientMap H x ∈ quotientSupport H (eval H τ f.val) ↔ eval H τ f.val x ≠ 0 :=
    Set.ext_iff.mp (quotientMap_preimage_quotientSupport H τ f.val) x
  rw [hm, hn]
  by_cases h : eval H τ f.val x = 0 <;> simp [h]

private theorem section_ext {f g : CompactFunctions H τ}
    (h : ∀ x, eval H τ f.val x = eval H τ g.val x) : f = g :=
  Subtype.ext (Subtype.ext (Subtype.ext (funext h)))

private def indicator (S : Patch H) : Module.End ℂ (CompactFunctions H τ) where
  toFun f := (exists_cut τ S f).choose
  map_add' f g := by
    apply section_ext τ
    intro x
    change _ = eval H τ (exists_cut τ S f).choose.val x + eval H τ (exists_cut τ S g).choose.val x
    rw [(exists_cut τ S (f+g)).choose_spec, (exists_cut τ S f).choose_spec,
      (exists_cut τ S g).choose_spec]
    split <;> first | rfl | simp
  map_smul' c f := by
    apply section_ext τ
    intro x
    change _ = c • eval H τ (exists_cut τ S f).choose.val x
    rw [(exists_cut τ S (c • f)).choose_spec, (exists_cut τ S f).choose_spec]
    split <;> first | rfl | simp

private theorem indicator_eval (S : Patch H) (f : CompactFunctions H τ) (x : G) :
    eval H τ (indicator τ S f).val x = if x ∈ S.s then eval H τ f.val x else 0 :=
  (exists_cut τ S f).choose_spec x

end Indicator

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M L N H : SourceSpace F}
    (C : SourceLevi M L) (D : SourceLevi M N) (x : rationalPoints M.G) (Q : SourceLevi L H)

local notation "G₀" => rationalPoints M.G
local notation "L₀" => rationalPoints L.G
local notation "α₀" => rationalPoints.mapEquiv M.α
local notation "β₀" => rationalPoints.mapEquiv L.α

open private Separation.originLevi from Langlands.Stabilization.Local.WeightedPadic.SourceJacquetActionProof
open private TemperedInduction.decompose from Langlands.Stabilization.Local.WeightedPadic.TemperedSectionIntegral

abbrev originAction : G₀ ≃ₜ* G₀ := (rationalTwist M.α).continuousAd C.L.chart.ambient C.L.z

theorem originAction_mul (g : G₀) : originAction C g * C.L.z = C.L.z * α₀ g :=
  ((rationalTwist M.α).right_eq_left_ad C.L.z g).symm

theorem split (p : parabolic C) :
    ∃ a : C.L.chart.U, p.val = C.L.chart.i (base C p) * a.val :=
  ⟨⟨_, residual C p⟩, (mul_inv_cancel_left _ _).symm⟩

theorem base_mul (m : L₀) (a : C.L.chart.U) (p : parabolic C)
    (h : p.val = C.L.chart.i m * a.val) : base C p = m := by
  let q : parabolic C := ⟨_, u_le C a.property⟩
  have he : p = embed C m * q := Subtype.ext h
  rw [he, map_mul, base_embed, (base_eq_one C q).mpr a.property, mul_one]

theorem originAction_parabolic (p : parabolic C) : ∃ q : parabolic C,
    q.val = originAction C p.val ∧ base C q = β₀ (base C p) := by
  obtain ⟨a, ha⟩ := split C p
  let u := C.L.chart.adU 1 a
  let q := embed C (β₀ (base C p)) * ⟨u.val, u_le C u.property⟩
  refine ⟨q, ?_, base_mul C _ u q rfl⟩
  apply mul_right_cancel (b := C.L.z)
  rw [originAction_mul, ha, map_mul]
  change C.L.chart.i _ * (C.L.chart.adU 1 a).val * C.L.z = _
  rw [mul_assoc, ← TemperedInduction.originU, ← mul_assoc, Separation.originLevi, mul_assoc]

theorem originAction_preimage (q : parabolic C) : ∃ p : parabolic C,
    q.val = originAction C p.val ∧ base C q = β₀ (base C p) := by
  obtain ⟨a, ha⟩ := split C q
  let u := (C.L.chart.adU 1).symm a
  let m := (rationalPoints.mapEquiv L.α).symm (base C q)
  let p := embed C m * ⟨u.val, u_le C u.property⟩
  have hm : β₀ m = base C q := MulEquiv.apply_symm_apply _ _
  refine ⟨p, ?_, by rw [base_mul C m u p rfl, hm]⟩
  apply mul_right_cancel (b := C.L.z)
  rw [originAction_mul, ha]
  change _ = _ * α₀ (C.L.chart.i m * u.val)
  rw [map_mul, ← mul_assoc, ← Separation.originLevi, mul_assoc _ C.L.z, TemperedInduction.originU,
    hm, show C.L.chart.adU 1 u = a from ContinuousMulEquiv.apply_symm_apply _ _, mul_assoc]

theorem originAction_symm_mem {g : G₀} (h : g ∈ parabolic C) : (originAction C).symm g ∈ parabolic C := by
  obtain ⟨p, he, -⟩ := originAction_preimage C ⟨_, h⟩
  change g = _ at he
  rw [he, ContinuousMulEquiv.symm_apply_apply]
  exact p.property

/-- A choice of base point in the orbit, for which the projected stabilizer
lies in the smaller parabolic and the twisting operator respects the base point. -/
structure OrbitBase where
  b : parabolic C
  stab : ∀ p : stabilizer C D x, base C (b⁻¹ * p.val * b) ∈ parabolic Q
  w : parabolic C
  origin : base C w = Q.L.z
  d : parabolic D
  move : x * b.val * w.val * C.L.z = d.val * D.L.z * α₀ (x * b.val)

private theorem compact_reps : ∃ K : Set L₀, IsCompact K ∧
    ∀ x, ∃ (p : parabolic Q) (k : L₀), k ∈ K ∧ x = p.val * k := by
  refine ⟨(Q.L.chart.K : Set L₀), Q.L.chart.compact, fun g => ?_⟩
  obtain ⟨m, a, k, h⟩ := TemperedInduction.decompose Q g
  refine ⟨embed Q m * ⟨a.val, u_le Q a.property⟩, k.val, k.property, ?_⟩
  rw [Subgroup.coe_mul, embed_val]
  exact h

section Quotient
variable {G : Type} [Group G] {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- Projection identities before taking coinvariants. -/
private structure Indicators (Q : SourceLevi L H) (ρ : Representation ℂ G V)
    (U : Subgroup G) (i : L₀ →* G) where
  cut : Patch (parabolic Q) → Module.End ℂ V
  empty : ∀ S, S.s = ∅ → ∀ v, cut S v = 0
  full : ∀ v, cut (Patch.all (parabolic Q)) v = v
  meet : ∀ S T v, cut (S.inter T) v = cut S (cut T v)
  join : ∀ S T v, cut (S.union T) v = cut S v + cut T v - cut S (cut T v)
  radical : ∀ S (a : U) v, cut S (ρ a.val v) = ρ a.val (cut S v)
  move : ∀ S g v, cut (S.right g) (ρ (i g) v) = ρ (i g) (cut S v)

namespace Indicators
variable {Q} {ρ : Representation ℂ G V} {U : Subgroup G} {i : rationalPoints L.G →* G}
    (Y : Indicators Q ρ U i) (σ : Representation ℂ (rationalPoints L.G) (Jacquet.Coinvariants ρ U))

local notation "j" => Jacquet.mk ρ U

private def descended (S : Patch (parabolic Q)) : Module.End ℂ (Jacquet.Coinvariants ρ U) :=
  Jacquet.lift ρ U ((j).comp (Y.cut S)) (by
    intro a
    apply LinearMap.ext
    intro v
    change j (Y.cut S (ρ a.val v)) = j (Y.cut S v)
    rw [Y.radical, Jacquet.mk_apply_subgroup])

private theorem descended_apply (S : Patch (parabolic Q)) (v : V) :
    Y.descended S (j v) = j (Y.cut S v) := rfl

private def projections (Y : Indicators Q ρ U i) (c : L₀ → ℂ)
    (hσ : ∀ m v, σ m (j v) = c m • j (ρ (i m) v)) : Cuts (parabolic Q) σ where
  compact := compact_reps Q
  cut := Y.descended
  empty := by
    intro S h w
    obtain ⟨v, rfl⟩ := Jacquet.mk_surjective ρ U w
    rw [descended_apply, Y.empty S h, map_zero]
  full := by
    intro w
    obtain ⟨v, rfl⟩ := Jacquet.mk_surjective ρ U w
    rw [descended_apply, Y.full]
  meet := by
    intro S T w
    obtain ⟨v, rfl⟩ := Jacquet.mk_surjective ρ U w
    rw [descended_apply, descended_apply, descended_apply, Y.meet]
  join := by
    intro S T w
    obtain ⟨v, rfl⟩ := Jacquet.mk_surjective ρ U w
    rw [descended_apply, descended_apply, descended_apply, descended_apply, Y.join, map_sub, map_add]
  move := by
    intro S g w
    obtain ⟨v, rfl⟩ := Jacquet.mk_surjective ρ U w
    rw [hσ, map_smul, descended_apply, descended_apply, hσ, Y.move]

private theorem formula [CharZero F] (hL : AdmissibleCharacter L) (Y : Indicators Q ρ U i)
    (c : L₀ → ℂ) (hσ : ∀ m v, σ m (j v) = c m • j (ρ (i m) v))
    (ha : IsAdmissible σ) (T : Module.End ℂ V) (B : Module.End ℂ (Jacquet.Coinvariants ρ U))
    (s : ℂ) (hB : ∀ v, B (j v) = s • j (T v))
    (hi : ∀ m w, σ (β₀ m) (B w) = (L.D.ω m : ℂ) • B (σ m w))
    (ht : ∀ S : Patch (parabolic Q), 1 ∈ S.s → ∃ S' : Patch (parabolic Q), 1 ∈ S'.s ∧
      ∀ v, Y.cut S' (ρ (i Q.L.z) (T v)) = ρ (i Q.L.z) (T (Y.cut S v))) :
    BaseChange.twistedDistribution L.D.dg σ ha B = 0 ∨ AdmissibleCharacter H ∧
      ∃ d : Dist H, (∀ a g, d (Hecke.TestFunction.pullback
        (BaseChange.twistedConjugationHomeomorph (rationalPoints.map H.α.hom) a) g) =
          (H.D.ω a : ℂ) * d g) ∧ BaseChange.twistedDistribution L.D.dg σ ha B = induce Q d := by
  apply trace_of_cuts Q hL σ ha B hi (Y.projections σ c hσ)
  rintro w ⟨S, hS, h⟩
  obtain ⟨S', hS', ht⟩ := ht S hS
  refine ⟨S', hS', ?_⟩
  obtain ⟨v, rfl⟩ := Jacquet.mk_surjective ρ U w
  change Y.descended S' (σ Q.L.z (B (j v))) = 0
  change Y.descended S (j v) = 0 at h
  rw [descended_apply] at h
  rw [hB, map_smul, hσ, map_smul, map_smul, descended_apply, ht, ← hσ,
    ← map_smul, ← hB, h, map_zero, map_zero]

end Indicators
end Quotient

namespace OrbitBase
variable {C D x Q} (E : OrbitBase C D x Q)
    (π : SmoothRep.{0,0,u} ℂ (rationalPoints N.G))

private def coord (q : parabolic C) : L₀ := base C (E.b⁻¹ * q)

private theorem coord_mul (p q : parabolic C) :
    E.coord (p * q) = E.coord p * base C q := by
  rw [coord, ← mul_assoc, map_mul, coord]

private def patch (S : Patch (parabolic Q)) : Patch (stabilizer C D x) where
  s := E.coord ⁻¹' S.s
  clopen := S.clopen.preimage ((base_continuous C).comp (continuous_const.mul continuous_id))
  left := by
    intro p q
    have he : E.coord (p.val * q) = base C (E.b⁻¹ * p.val * E.b) * E.coord q := by
      simp only [coord, map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
    simp only [Set.mem_preimage, he]
    exact S.left ⟨_, E.stab p⟩ _

private def cut (S : Patch (parabolic Q)) : Module.End ℂ (Sections C D x π) :=
  indicator (fiber C D x π) (E.patch S)

local notation "ev" => value C D x π
local notation "R" => action C D x π
local notation "U" => parabolicRadicalPoints C.L.incl C.L.radical

private theorem cut_apply (S : Patch (parabolic Q)) (v : Sections C D x π) (q : parabolic C) :
    ev (E.cut π S v) q = if E.coord q ∈ S.s then ev v q else 0 :=
  indicator_eval _ _ _ _

private theorem act_apply (p : parabolic C) (v : Sections C D x π) (q : parabolic C) :
    ev (R p v) q = ev v (q * p) := rfl

private theorem value_ext {v w : Sections C D x π} (h : ∀ q, ev v q = ev w q) : v = w :=
  section_ext (fiber C D x π) h

private theorem commute (S : Patch (parabolic Q)) (p : parabolic C) (v : Sections C D x π) :
    E.cut π (S.right (base C p)) (R p v) = R p (E.cut π S v) := by
  apply value_ext π
  intro q
  rw [cut_apply, act_apply, act_apply, cut_apply, coord_mul]
  rfl

private theorem levi_eq (m : L₀) : leviToParabolicPoints C.L.incl C.L.levi m = embed C m :=
  Subtype.ext (C.L.points m).symm

private theorem radical_commute (S : Patch (parabolic Q)) (n : U) (v : Sections C D x π) :
    E.cut π S (R n.val v) = R n.val (E.cut π S v) := by

    have hn : base C n.val = 1 := (base_eq_one C _).mpr (by rw [C.L.range]; exact (show n.val.val ∈ pointImage (C.L.radical ≫ C.L.incl) from n.property))
    have hs : S.right (base C n.val) = S := by
      apply Patch.ext
      ext g
      simp only [Patch.right, Set.mem_preimage, hn, mul_one]
    have h := E.commute π S n.val v
    rwa [hs] at h

private theorem levi_commute (S : Patch (parabolic Q)) (g : L₀) (v : Sections C D x π) :
    E.cut π (S.right g) (R (leviToParabolicPoints C.L.incl C.L.levi g) v) =
      R (leviToParabolicPoints C.L.incl C.L.levi g) (E.cut π S v) := by
  let p := leviToParabolicPoints C.L.incl C.L.levi g
  have he : base C p = g := (congrArg (base C) (levi_eq (C := C) g)).trans (base_embed C g)
  have h := E.commute π S p v
  rw [he] at h
  exact h

private def system (E : OrbitBase C D x Q) : Indicators Q R U
    (leviToParabolicPoints C.L.incl C.L.levi) where
  cut := E.cut π
  empty := by
    intro S h v
    apply value_ext π
    intro q
    rw [cut_apply, h, ite_eq_right (Set.notMem_empty _)]
    rfl
  full := by
    intro v
    apply value_ext π
    intro q
    rw [cut_apply, ite_eq_left (show E.coord q ∈ (Patch.all (parabolic Q)).s from Set.mem_univ _)]
  meet := by
    intro S T v
    apply value_ext π
    intro q
    simp only [cut_apply, Patch.inter, Set.mem_inter_iff, ite_and]
  join := by
    intro S T v
    apply value_ext π
    intro q
    change _ = ev (E.cut π S v) q + ev (E.cut π T v) q - ev (E.cut π S (E.cut π T v)) q
    simp only [cut_apply, Patch.union, Set.mem_union]
    by_cases hs : E.coord q ∈ S.s <;> by_cases ht : E.coord q ∈ T.s <;> simp [hs, ht]
  radical := E.radical_commute π
  move := E.levi_commute π

private def nextPatch (S : Patch (parabolic Q)) : Patch (parabolic Q) where
  s := (originAction Q).symm ⁻¹' S.s
  clopen := S.clopen.preimage (originAction Q).symm.continuous
  left := by
    intro p g
    simp only [Set.mem_preimage, map_mul]
    exact S.left ⟨_, originAction_symm_mem Q p.property⟩ _

private theorem next_point (q : parabolic C) :
    ∃ p : parabolic C, (originAction Q).symm (E.coord q) = E.coord p ∧
      x * (q * embed C Q.L.z).val * C.L.z = E.d.val * D.L.z * α₀ (x * p.val) := by
  let e := embed C Q.L.z
  let t := E.w⁻¹ * (E.b⁻¹ * q) * e
  obtain ⟨a, ha, hb⟩ := originAction_preimage C t
  refine ⟨E.b * a, ?_, ?_⟩
  · have hb' : Q.L.z⁻¹ * E.coord q * Q.L.z = β₀ (base C a) := by
      change base C (E.w⁻¹ * (E.b⁻¹ * q) * embed C Q.L.z) = _ at hb
      rw [map_mul, map_mul, map_inv, E.origin, base_embed] at hb
      exact hb
    rw [ContinuousMulEquiv.symm_apply_eq]
    have h : E.coord (E.b * a) = base C a := by rw [coord, inv_mul_cancel_left]
    rw [h]
    apply mul_right_cancel (b := Q.L.z)
    rw [originAction_mul, ← hb', ← mul_assoc Q.L.z, mul_inv_cancel_left]
  · have he : q * e = E.b * E.w * t := by
      dsimp only [t]
      group
    change x * (q * e).val * C.L.z = _
    rw [he, Subgroup.coe_mul, Subgroup.coe_mul, ha, Subgroup.coe_mul]
    calc
      _ = x * E.b.val * E.w.val * (originAction C a.val * C.L.z) := by simp only [mul_assoc]
      _ = _ := by
        rw [originAction_mul, ← mul_assoc, E.move, ← mul_assoc x E.b.val, map_mul _ (x * E.b.val),
          mul_assoc]

variable (A : Module.End ℂ π) (T : Module.End ℂ (Sections C D x π))

private theorem ite_comm {V : Type u} [AddCommGroup V] [Module ℂ V] {P Q : Prop}
    [Decidable P] [Decidable Q] {v w y z : V} {c : ℂ} {f g : Module.End ℂ V}
    (h : P ↔ Q) (hw : w = if Q then v else 0)
    (hy : y = c • f (g v)) (hz : z = c • f (g w)) : (if P then y else 0) = z := by
  rw [hz, hw]
  by_cases hp : P
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp), hy]
  · rw [ite_eq_right hp, ite_eq_right (mt h.mpr hp), map_zero, map_zero, smul_zero]

private theorem twist_cut (ht : AtOrigin C D x π A T) (S : Patch (parabolic Q))
    (v : Sections C D x π) :
    E.cut π (nextPatch S) (R (embed C Q.L.z) (T v)) =
      R (embed C Q.L.z) (T (E.cut π S v)) := by
  apply value_ext π
  intro q
  obtain ⟨p, hp, he⟩ := E.next_point q
  obtain ⟨a, ha⟩ := split D E.d
  rw [ha] at he
  let r := q * embed C Q.L.z
  have h1 := ht v r (base D E.d) a p he
  have h2 := ht (E.cut π S v) r (base D E.d) a p he
  have h3 := E.cut_apply π S v p
  have hm : E.coord q ∈ (nextPatch S).s ↔ E.coord p ∈ S.s :=
    iff_of_eq (congrArg (· ∈ S.s) hp)
  refine (E.cut_apply π (nextPatch S) (R (embed C Q.L.z) (T v)) q).trans ?_
  exact ite_comm hm h3 ((act_apply π (embed C Q.L.z) (T v) q).trans h1)
    ((act_apply π (embed C Q.L.z) (T (E.cut π S v)) q).trans h2)

include E in
/-- Trace formula on a fixed compact orbit with a compatible base point. -/
theorem trace [CharZero F] (hL : AdmissibleCharacter L) (t : Dist L)
    (ht : OrbitTrace C D x π A t) : t = 0 ∨ AdmissibleCharacter H ∧
      ∃ d : Dist H, (∀ a g, d (Hecke.TestFunction.pullback
        (BaseChange.twistedConjugationHomeomorph (rationalPoints.map H.α.hom) a) g) =
          (H.D.ω a : ℂ) * d g) ∧ t = induce Q d := by
  obtain ⟨T, σ, ha, B, hT, hσ, hB, hi, rfl⟩ := ht
  refine Indicators.formula σ hL (E.system π)
    (fun m => ((C.L.chart.root 1 : ℂ) / (C.L.chart.root m : ℂ))) hσ ha T B
    (C.L.chart.root 1 : ℂ)⁻¹ hB hi ?_
  intro S hS
  refine ⟨nextPatch S, ?_, ?_⟩
  · change (originAction Q).symm 1 ∈ S.s
    rwa [map_one]
  · intro v
    rw [levi_eq (C := C) Q.L.z]
    exact E.twist_cut π A T hT S v

end OrbitBase
end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
