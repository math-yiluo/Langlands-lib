import Langlands.BaseChange.Unitary.ElementaryOrbitMass
import Batteries.Tactic.OpenPrivate

open private centralizerIdEquiv from Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma

/-! # Matching orbit masses of the elementary functions at corresponding elements -/

noncomputable section

open Langlands.Shimura (CompactOpenLevel)
open Langlands.TraceFormula Langlands.QuotientIntegration
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Langlands.BaseChange.Unitary

theorem val_eqMpr_continuousMulEquiv {G P : Type*} [Group G] [TopologicalSpace G] [Mul P]
    [TopologicalSpace P] {H K : Subgroup G} (hHK : K = H) (h : (P ≃ₜ* K) = (P ≃ₜ* H))
    (e : P ≃ₜ* H) (z : P) : ((h.mpr e z : K) : G) = e z := by
  subst hHK
  rfl

theorem SimilitudeModel.val_centralizerIdEquiv {S : Type*} [CommRing S] [TopologicalSpace S]
    {n : ℕ} (C : SimilitudeModel S n) (x : C.G) (z : C.centralizer x) :
    ((centralizerIdEquiv C x z : twistedCentralizer (MonoidHom.id C.G) x) : C.G) = z := by
  unfold centralizerIdEquiv
  exact val_eqMpr_continuousMulEquiv (twistedCentralizer_id x) _ _ z

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

/-- Subgroups of a Borel group carry the Borel structure. -/
local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H := Subtype.borelSpace _

section ElementarySets

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem elementarySupport_one_eq (K : CompactOpenLevel G) (M : Subgroup G) (t : G) :
    elementarySupport K M t 1 = elementarySet (MonoidHom.id G) K.subgroup M t :=
  rfl

theorem elementarySupport_eq_elementarySet (K : CompactOpenLevel G) (M : Subgroup G) (t : G)
    (σ : MulAut G) :
    elementarySupport K M t σ = elementarySet σ.toMonoidHom K.subgroup M t :=
  rfl

end ElementarySets

section GroupIdentities

variable {Γ : Type*} [Group Γ]

theorem conj_chain_aux (P C G H a : Γ) :
    (P⁻¹ * C * G * H) * a * (P⁻¹ * C * G * H)⁻¹ =
      P⁻¹ * (C * (G * (H * a * H⁻¹) * G⁻¹) * C⁻¹) * P := by
  group

theorem conj_back_aux (G Y : Γ) : G * (G⁻¹ * Y * G) * G⁻¹ = Y := by
  group

end GroupIdentities

namespace ElementaryLeviLevel

universe u v z w a b r c d e

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n}
  {p : SimilitudeElementaryParameter D}
  {KF : CompactOpenLevel D.base.G} {KL : CompactOpenLevel D.upper.G}
  {A : Type c} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
  (L : ElementaryLeviLevel.{u, v, z, w, a, b, r, c, d, e} (A := A) p KF KL)

attribute [local instance] ElementaryLeviLevel.field ElementaryLeviLevel.commRing

set_option maxHeartbeats 1000000 in
/-- The centralizer part of the composite transport of `L`. -/
theorem elementaryTransport_spec {m₀ : p.leviF} {m₁ : p.leviL} {c : A}
    (hm₀ : (m₀ : D.base.G) ∈ KF.subgroup) (hm₁ : (m₁ : D.upper.G) ∈ KL.subgroup)
    (hc : L.level.correspondsThrough L.twist (L.fixedF m₀) (L.fixedL m₁) c)
    (g : D.base.G) (g' : D.upper.G)
    (z : twistedCentralizer (MonoidHom.id D.base.G)
      (twistedConj (MonoidHom.id D.base.G) g ((m₀ : D.base.G) * p.base.t.val))) :
    ∃ (x : p.leviF) (y : p.leviL), (x : D.base.G) = g * z * g⁻¹ ∧
      (y : D.upper.G) = g' * ((L.elementaryTransport hm₀ hm₁ hc g g').hom z).val * g'⁻¹ ∧
      ((L.fixedL y : L.level.GE) : A) = c * ((L.fixedF x : L.level.G) : A) * c⁻¹ :=
  leviKottwitzTransport_spec (G := D.base.G) (G' := D.upper.G) (K := KF.subgroup) (M := p.leviF)
    (t := p.base.t.val) (θ' := D.action.toMonoidHom) (K' := KL.subgroup) (M' := p.leviL)
    (u := p.upper.t.val) (fun z hz => p.commute_base z hz) (p.leviDescent_base KF)
    L.action_mem_leviL (fun z hz => p.commute_upper _ (L.action_mem_leviL z hz))
    L.leviDescent_upper L.twist L.fixedF.toMulEquiv L.fixedL.toMulEquiv L.fixedF_leviTwist
    L.fixedL_leviTwist (fun _ => ⟨L.mem_KF_of_fixedF, L.fixedF_mem_K⟩)
    (fun _ => ⟨L.mem_KL_of_fixedL, L.fixedL_mem_KE⟩) hm₀ hm₁ hc g g' z

/-- Kottwitz's relation between fixed points read in the coefficient charts. -/
theorem ambientChart_fixedL_eq {x' : p.leviF} {y' : p.leviL} {c : A}
    (hxy : ((L.fixedL y' : L.level.GE) : A) = c * ((L.fixedF x' : L.level.G) : A) * c⁻¹)
    (w : D.upper.unitary.W) :
    L.ambientChart w (D.upper.matrixUnit y'.val) =
      L.levelChart w c * L.ambientChart w (D.ambientExtend (D.base.matrixUnit x'.val)) *
        (L.levelChart w c)⁻¹ := by
  rw [← L.matrixChart_fixedL, hxy, map_mul, map_mul, map_inv, L.matrixChart_fixedF,
    D.baseChange_matrixUnit]

/-- Ambient conjugation read in a coefficient chart. -/
theorem ambientChart_conj (w : D.upper.unitary.W) {h a a' : D.upper.H}
    (hh : MulAut.conj h a = a') :
    L.ambientChart w h * L.ambientChart w a * (L.ambientChart w h)⁻¹ = L.ambientChart w a' := by
  rw [← hh, MulAut.conj_apply, map_mul, map_mul, map_inv]

/-- Conjugation of `g⁻¹ y g` back to `y`, read in a coefficient chart. -/
theorem ambientChart_twistedConj_id (w : D.upper.unitary.W) (g y : D.base.G) :
    L.ambientChart w (D.ambientExtend (D.base.matrixUnit g)) *
        L.ambientChart w (D.ambientExtend (D.base.matrixUnit
          (twistedConj (MonoidHom.id D.base.G) g y))) *
        (L.ambientChart w (D.ambientExtend (D.base.matrixUnit g)))⁻¹ =
      L.ambientChart w (D.upper.matrixUnit (D.baseChange y)) := by
  rw [D.baseChange_matrixUnit, twistedConj_apply, MonoidHom.id_apply]
  simp only [map_mul, map_inv]
  exact conj_back_aux _ _

/-- The norm of a twisted conjugate, read in a coefficient chart. -/
theorem ambientChart_norm_twistedConj (w : D.upper.unitary.W) (g' δ : D.upper.G) :
    L.ambientChart w (D.upper.matrixUnit (D.norm (twistedConj D.action.toMonoidHom g' δ))) =
      (L.ambientChart w (D.upper.matrixUnit g'))⁻¹ *
        L.ambientChart w (D.upper.matrixUnit (D.norm δ)) *
        L.ambientChart w (D.upper.matrixUnit g') := by
  rw [twistedConj_apply, MulEquiv.coe_toMonoidHom, D.norm_twistedConj]
  simp only [map_mul, map_inv]

/-- The conjugator obtained by composing the descent with Kottwitz's relation carries the
chart of `γ` to the chart of the norm of the twisted conjugate. -/
theorem ambientChart_conj_chain {m₀ : p.leviF} {m₁ : p.leviL} {c : A}
    (hc : L.level.correspondsThrough L.twist (L.fixedF m₀) (L.fixedL m₁) c)
    (g : D.base.G) (g' : D.upper.G) {γ : D.base.G} (hx : D.base.H)
    (hhx : MulAut.conj hx (D.base.matrixUnit γ) =
      D.base.matrixUnit (twistedConj (MonoidHom.id D.base.G) g ((m₀ : D.base.G) * p.base.t.val)))
    (w : D.upper.unitary.W) :
    ((L.ambientChart w (D.upper.matrixUnit g'))⁻¹ * L.levelChart w c *
        L.ambientChart w (D.ambientExtend (D.base.matrixUnit g)) *
        L.ambientChart w (D.ambientExtend hx)) *
        L.ambientChart w (D.ambientExtend (D.base.matrixUnit γ)) *
      ((L.ambientChart w (D.upper.matrixUnit g'))⁻¹ * L.levelChart w c *
        L.ambientChart w (D.ambientExtend (D.base.matrixUnit g)) *
        L.ambientChart w (D.ambientExtend hx))⁻¹ =
      L.ambientChart w (D.upper.matrixUnit (D.norm (twistedConj D.action.toMonoidHom g'
        ((m₁ : D.upper.G) * p.upper.t.val)))) := by
  have e1 : L.ambientChart w (D.ambientExtend hx) *
      L.ambientChart w (D.ambientExtend (D.base.matrixUnit γ)) *
        (L.ambientChart w (D.ambientExtend hx))⁻¹ =
      L.ambientChart w (D.ambientExtend (D.base.matrixUnit
        (twistedConj (MonoidHom.id D.base.G) g ((m₀ : D.base.G) * p.base.t.val)))) := by
    rw [← hhx, MulAut.conj_apply, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
  rw [L.ambientChart_norm_twistedConj, L.chart_norm_mul_eq hc w,
    ← L.ambientChart_twistedConj_id w g, ← e1]
  group

/-- The chart of the twisted-side image, from Kottwitz's relation between the Levi points. -/
theorem ambientChart_transport_eq {x' : p.leviF} {y' : p.leviL} {c : A}
    (hxy : ((L.fixedL y' : L.level.GE) : A) = c * ((L.fixedF x' : L.level.G) : A) * c⁻¹)
    (g zv : D.base.G) (g' : D.upper.G) (hx b : D.base.H) (hx' : (x' : D.base.G) = g * zv * g⁻¹)
    (hbz : D.base.matrixUnit zv = MulAut.conj hx b) (w : D.upper.unitary.W) :
    L.ambientChart w (D.upper.matrixUnit (g'⁻¹ * (y' : D.upper.G) * g')) =
      ((L.ambientChart w (D.upper.matrixUnit g'))⁻¹ * L.levelChart w c *
        L.ambientChart w (D.ambientExtend (D.base.matrixUnit g)) *
        L.ambientChart w (D.ambientExtend hx)) *
        L.ambientChart w (D.ambientExtend b) *
      ((L.ambientChart w (D.upper.matrixUnit g'))⁻¹ * L.levelChart w c *
        L.ambientChart w (D.ambientExtend (D.base.matrixUnit g)) *
        L.ambientChart w (D.ambientExtend hx))⁻¹ := by
  have h1 : L.ambientChart w (D.upper.matrixUnit (g'⁻¹ * (y' : D.upper.G) * g')) =
      (L.ambientChart w (D.upper.matrixUnit g'))⁻¹ * L.ambientChart w (D.upper.matrixUnit y'.val) *
        L.ambientChart w (D.upper.matrixUnit g') := by
    simp only [map_mul, map_inv]
  have h2 : L.ambientChart w (D.ambientExtend (D.base.matrixUnit x'.val)) =
      L.ambientChart w (D.ambientExtend (D.base.matrixUnit g)) *
        (L.ambientChart w (D.ambientExtend hx) * L.ambientChart w (D.ambientExtend b) *
          (L.ambientChart w (D.ambientExtend hx))⁻¹) *
        (L.ambientChart w (D.ambientExtend (D.base.matrixUnit g)))⁻¹ := by
    rw [hx']
    simp only [map_mul, map_inv, hbz, MulAut.conj_apply]
  rw [h1, L.ambientChart_fixedL_eq hxy w, h2]
  exact (conj_chain_aux _ _ _ _ _).symm

set_option maxHeartbeats 1000000 in
/-- The composite transport is read in the coefficient charts: it carries an element of the
centralizer of `g⁻¹ m₀ t g` that is conjugate by `hx` to an element `b` of the commutant of `γ`
to the conjugate by `hd` of the scalar extension of `b`. -/
theorem matrixUnit_elementaryTransport {m₀ : p.leviF} {m₁ : p.leviL} {c : A}
    (hm₀ : (m₀ : D.base.G) ∈ KF.subgroup) (hm₁ : (m₁ : D.upper.G) ∈ KL.subgroup)
    (hc : L.level.correspondsThrough L.twist (L.fixedF m₀) (L.fixedL m₁) c)
    (g : D.base.G) (g' : D.upper.G) {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ)
    (hx : D.base.H)
    (hhx : MulAut.conj hx (D.base.matrixUnit γ) =
      D.base.matrixUnit (twistedConj (MonoidHom.id D.base.G) g ((m₀ : D.base.G) * p.base.t.val)))
    (hd : D.upper.H)
    (hhd : MulAut.conj hd (D.upper.matrixUnit (D.baseChange γ)) =
      D.upper.matrixUnit (D.norm (twistedConj D.action.toMonoidHom g'
        ((m₁ : D.upper.G) * p.upper.t.val))))
    (z : twistedCentralizer (MonoidHom.id D.base.G)
      (twistedConj (MonoidHom.id D.base.G) g ((m₀ : D.base.G) * p.base.t.val)))
    (b : D.base.H) (hbz : D.base.matrixUnit z.val = MulAut.conj hx b)
    (hb : Commute b (D.base.matrixUnit γ)) :
    D.upper.matrixUnit ((L.elementaryTransport hm₀ hm₁ hc g g').hom z).val =
      MulAut.conj hd (D.ambientExtend b) := by
  obtain ⟨x', y', hx', hy', hxy⟩ := L.elementaryTransport_spec hm₀ hm₁ hc g g' z
  have hT : ((L.elementaryTransport hm₀ hm₁ hc g g').hom z).val =
      g'⁻¹ * (y' : D.upper.G) * g' := by
    rw [hy']
    group
  rw [hT]
  apply L.ambientChart_injective
  intro w
  have ha : ((L.ambientChart w (D.ambientExtend (D.base.matrixUnit γ)) :
      GeneralLinear n (L.coefficientField w)) :
        Matrix (Fin n) (Fin n) (L.coefficientField w)).charpoly.Separable := by
    rw [← D.baseChange_matrixUnit, val_ambientChart, Matrix.charpoly_map]
    exact (D.regular_baseChange hγ w).map
  have hB : Commute (L.ambientChart w (D.ambientExtend b))
      (L.ambientChart w (D.ambientExtend (D.base.matrixUnit γ))) :=
    (hb.map D.ambientExtend).map (L.ambientChart w)
  rw [L.ambientChart_transport_eq hxy g z.val g' hx b hx' hbz w, MulAut.conj_apply, map_mul,
    map_mul, map_inv]
  exact units_conj_eq_of_commute_regular ha hB (L.ambientChart_conj_chain hc g g' hx hhx w)
    (L.ambientChart_conj w hhd)

set_option maxHeartbeats 1000000 in
/-- The composite transport carries the transported Haar measure of the ordinary centralizer to
that of the twisted centralizer. -/
theorem elementaryTransport_centralizer {m₀ : p.leviF} {m₁ : p.leviL} {c : A}
    (hm₀ : (m₀ : D.base.G) ∈ KF.subgroup) (hm₁ : (m₁ : D.upper.G) ∈ KL.subgroup)
    (hc : L.level.correspondsThrough L.twist (L.fixedF m₀) (L.fixedL m₁) c)
    (g : D.base.G) (g' : D.upper.G) {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ)
    (hX : D.base.H)
    (hhX : MulAut.conj hX (D.base.matrixUnit γ) =
      D.base.matrixUnit (twistedConj (MonoidHom.id D.base.G) g ((m₀ : D.base.G) * p.base.t.val)))
    (hνX : D.base.multiplier γ = D.base.multiplier
      (twistedConj (MonoidHom.id D.base.G) g ((m₀ : D.base.G) * p.base.t.val)))
    (hd : D.upper.H)
    (hhd : MulAut.conj hd (D.upper.matrixUnit (D.baseChange γ)) =
      D.upper.matrixUnit (D.norm (twistedConj D.action.toMonoidHom g'
        ((m₁ : D.upper.G) * p.upper.t.val))))
    (hνd : D.base.multiplier γ = D.scalarNorm (D.upper.multiplier
      (twistedConj D.action.toMonoidHom g' ((m₁ : D.upper.G) * p.upper.t.val))))
    (z : D.base.centralizer γ) :
    (L.elementaryTransport hm₀ hm₁ hc g g').hom
        (((D.base.centralizerConj hγ hX hhX hνX).trans (centralizerIdEquiv D.base _)) z) =
      D.twistedCentralizerConj hγ hd hhd hνd z := by
  apply Subtype.ext
  apply D.upper.matrixUnit_injective
  rw [L.matrixUnit_elementaryTransport hm₀ hm₁ hc g g' hγ hX hhX hd hhd _ (D.base.matrixUnit z.val)
    (by rw [ContinuousMulEquiv.trans_apply, SimilitudeModel.val_centralizerIdEquiv,
      SimilitudeModel.centralizerConj_matrixUnit])
    (D.base.mem_centralizer_iff.mp z.property), D.twistedCentralizerConj_matrixUnit]

set_option maxHeartbeats 1000000 in
/-- Labesse's Proposition 3 for one pair of corresponding classes: the orbit mass sums of the
ordinary elementary support at `x ∼ m₀ t` and of the twisted elementary support at `δ ∼ m₁ u`
agree for the measures transported from one Haar measure on the centralizer of `γ`. -/
theorem orbitMassSum_eq_of_correspondsThrough {m₀ : p.leviF} {m₁ : p.leviL} {c : A}
    (hm₀ : (m₀ : D.base.G) ∈ KF.subgroup) (hm₁ : (m₁ : D.upper.G) ∈ KL.subgroup)
    (hc : L.level.correspondsThrough L.twist (L.fixedF m₀) (L.fixedL m₁) c)
    {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ) (μ : Measure (D.base.centralizer γ))
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {x : D.base.G} (g : D.base.G)
    (hxg : twistedConj (MonoidHom.id D.base.G) g ((m₀ : D.base.G) * p.base.t.val) = x)
    (hX : D.base.H) (hhX : MulAut.conj hX (D.base.matrixUnit γ) = D.base.matrixUnit x)
    (hνX : D.base.multiplier γ = D.base.multiplier x)
    {δ : D.upper.G} (g' : D.upper.G)
    (hδg : twistedConj D.action.toMonoidHom g' ((m₁ : D.upper.G) * p.upper.t.val) = δ)
    (hd : D.upper.H)
    (hhd : MulAut.conj hd (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm δ))
    (hνd : D.base.multiplier γ = D.scalarNorm (D.upper.multiplier δ))
    (mF : Measure (twistedCentralizer (MonoidHom.id D.base.G) x))
    (mL : Measure (twistedCentralizer D.action.toMonoidHom δ))
    (hmF : mF = μ.map ((D.base.centralizerConj hγ hX hhX hνX).trans
      (centralizerIdEquiv D.base x) : D.base.centralizer γ → _))
    (hmL : mL = μ.map (D.twistedCentralizerConj hγ hd hhd hνd : D.base.centralizer γ → _)) :
    orbitMassSum (saturatedFixedCosets (MonoidHom.id D.base.G) x KF.subgroup
        (elementarySupport KF p.leviF p.base.t.val 1)) mF =
      orbitMassSum (saturatedFixedCosets D.action.toMonoidHom δ KL.subgroup
        (elementarySupport KL p.leviL p.upper.t.val D.action)) mL := by
  subst hxg hδg
  rw [elementarySupport_one_eq, elementarySupport_eq_elementarySet]
  let Ψ : D.base.centralizer γ ≃ₜ* twistedCentralizer D.action.toMonoidHom
      (twistedConj D.action.toMonoidHom g' ((m₁ : D.upper.G) * p.upper.t.val)) :=
    D.twistedCentralizerConj hγ hd hhd hνd
  have : (μ.map Ψ).IsHaarMeasure := Ψ.isHaarMeasure_map μ
  have : (μ.map Ψ).IsMulRightInvariant := isMulRightInvariant_map Ψ μ
  have hmL' : mL = μ.map Ψ := hmL
  subst hmL'
  exact orbitMassSum_map_eq (L.elementaryTransport hm₀ hm₁ hc g g') μ
    ((D.base.centralizerConj hγ hX hhX hνX).trans (centralizerIdEquiv D.base _))
    Ψ mF _ hmF rfl
    (L.elementaryTransport_centralizer hm₀ hm₁ hc g g' hγ hX hhX hνX hd hhd hνd)

end ElementaryLeviLevel

end Langlands.BaseChange.Unitary
