import Langlands.Endoscopy.Weighted.FacetCoverGraph
import Langlands.Endoscopy.Weighted.TameOperatorRelation

/-! # The principal-unit subgroup of the target torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.CoverComparison

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {I : Type i} [Finite I]
  {β : Module.Basis I ℤ (Chart.corootModule R)} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {J : GroupScheme (Spec (CommRingCat.of F))} {p : J ⟶ C.G}
  {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'} {E : Chart R Q}
  {J' : GroupScheme (Spec (CommRingCat.of L))} {p' : J' ⟶ E.G}
  (S : C.CoverGenerators p β) (T : E.CoverGenerators p' β)

local notation "K" => SeparableClosure F
local notation "K'" => SeparableClosure L
local notation "Ψ" => C.p.toSplitPinning.rootDatum
local notation "ι" => C.p.toSplitPinning.rootIndex
local notation "Γ" => Gal(K/F)
local notation "Γ'" => Gal(K'/L)

omit [Finite I] in
theorem principal_inj : Function.Injective (principal T) :=
  eval_inj T ((tame_inj B').comp Subtype.val_injective)

omit [Finite I] in
theorem principal_pow {n : ℕ} (hn : n.Coprime (ringChar k)) :
    Function.Bijective (fun a : I → B'.principalUnits => a ^ n) := by
  have h := (B'.principalPowEquiv hn).bijective
  constructor
  · intro a b e
    exact funext fun j => h.injective (congrFun e j)
  · intro b
    choose a ha using fun j => h.surjective (b j)
    exact ⟨a, funext ha⟩

omit [Finite I] in
theorem weyl_coprime (C : Chart R P) {N : ℕ} (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) :
    (Nat.card C.p.toSplitPinning.rootDatum.weylGroup).Coprime (ringChar k) := by
  let := Ngo.finite_weylGroup D.datum
  have hn : ¬ ringChar k ∣ Nat.card D.datum.weylGroup :=
    not_dvd_card_of_lattice hp.1 ((Nat.add_le_add_right hr 2).trans hp.2.1)
      ((RootPairing.Equiv.weightHom D.datum).comp D.datum.weylGroup.subtype)
      ((RootPairing.Equiv.weightHom_injective D.datum).comp Subtype.val_injective)
  exact (hp.1.coprime_iff_not_dvd.mpr fun hd => hn (hd.trans C.L.weyl_dvd)).symm

omit [Finite I] in
theorem ker_transfer (Q : TameGrading B') (x : B'.tameFieldˣ) :
    Q.leadingTransfer Q x = 1 ↔ x ∈ B'.principalUnits := by
  rw [Q.mem_principalUnits_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hx := Q.sameGradedTerm_leadingTransfer Q x
    rwa [h, Units.val_one] at hx
  · exact (Q.leadingTransfer_eq_of_sameGradedTerm Q Q (x := x) (y := 1) h).trans (map_one _)

omit [Finite I] in
theorem multiplier {t : Transport R k} (hC : C.Realizes t) {τ : TameOperator k}
    {σ : Γ} (hσ : τ.RealizedBy B σ) (a : R) :
    ∃ u : B.tameFieldˣ, HasLead P (t.shift τ a) u.val (t.residue τ a) ∧
      σ • S.lift a = S.cor (t.index τ a) (tame B u) * S.lift (t.index τ a) ∧
      ∀ v, σ • S.cor a v = S.cor (t.index τ a) (Units.map σ.toMonoidHom v) := by
  obtain ⟨c, h, hc⟩ := hC.multiplier τ σ hσ a
  have hne : c.val ≠ 0 := by
    intro h0
    have e : c = 0 := Subtype.ext h0
    rw [e, map_zero] at h
    exact (t.residue τ a).ne_zero h.symm
  exact ⟨Units.mk0 c.val hne, ⟨c.property, h⟩, galois S hC hσ a _ hc⟩

omit [Finite I] in
theorem galois_tame {σ : Γ} {s : Gal(B.tameField/F)}
    (hs : ∀ x : B.tameField, σ x.val = (s x).val) (u : B.tameFieldˣ) :
    Units.map σ.toMonoidHom (tame B u) = tame B (Units.map s.toMonoidHom u) := Units.ext (hs u.val)

theorem principal_stable {t : Transport R k} (hE : E.Realizes t) (δ : Γ')
    (g) (hg : g ∈ (principal T).range) : δ • g ∈ (principal T).range := by
  obtain ⟨x, rfl⟩ := hg
  refine column_induction β (p := fun x => δ • principal T x ∈ (principal T).range)
    (by rw [map_one, smul_one]; exact (principal T).range.one_mem) ?_ ?_ x
  · intro y z hy hz
    rw [map_mul, smul_mul']
    exact (principal T).range.mul_mem hy hz
  · intro a v
    let τ := B'.operatorOf δ
    have hδ : τ.RealizedBy B' δ := B'.operatorOf_realizedBy δ
    obtain ⟨_, -, -, hc⟩ := multiplier T hE hδ a
    obtain ⟨s, hs, es⟩ := hδ
    let w := Units.map s.toMonoidHom v.val
    have hw : w ∈ B'.principalUnits := by
      rw [← ker_transfer Q]
      apply Units.ext
      have e := Q.leadingTransfer_galois Q hs hs (x := v.val) (y := w) rfl
      rw [(ker_transfer Q _).mpr v.property, Units.val_one, map_one] at e
      exact e.symm
    refine ⟨column β (t.index τ a) (⟨w, hw⟩ : B'.principalUnits), ?_⟩
    unfold principal
    rw [eval_column, eval_column, hc]
    exact congrArg (T.cor _) (galois_tame es v.val).symm

omit [Finite I] in
theorem principal_commutes (x : I → K'ˣ) (a : I → B'.principalUnits) :
    T.tor x * principal T a = principal T a * T.tor x := by
  change T.tor x * T.tor _ = T.tor _ * T.tor x
  rw [← map_mul, ← map_mul, mul_comm]

variable {S T} (h : Signs S T) (m : Link S T)

include h
omit [Finite I] in
theorem principal_reflect (i j : ι) (v : B'.principalUnits) :
    T.lift (C.L.index i) * principal T (column β (C.L.index j) v) * (T.lift (C.L.index i))⁻¹ =
      principal T (column β (C.L.index ((Ψ).reflectionPerm i j)) v) := by
  obtain ⟨_, -, hv⟩ := h.act _ _ _ (reflection_index C i j)
  unfold principal
  rw [eval_column, eval_column]
  exact (conjugate_lift T _ _ _ (reflection_index C i j) _ hv).2 _

theorem principal_normal (x : m.M) : m.φ x ∈ Subgroup.normalizer (principal T).range := by
  have ht (y : I → K'ˣ) : T.tor y ∈ Subgroup.normalizer (principal T).range := by
    intro g
    have he (z) (hz : z ∈ (principal T).range) : T.tor y * z = z * T.tor y := by
      obtain ⟨a, rfl⟩ := hz
      exact principal_commutes T y a
    constructor
    · intro hg
      rwa [he _ hg, mul_inv_cancel_right]
    · intro hg
      have eq := he _ hg
      rw [mul_assoc (T.tor y * g), inv_mul_cancel, mul_one] at eq
      rwa [mul_left_cancel eq] at hg
  refine m.induction (p := fun _ g _ => g ∈ Subgroup.normalizer (principal T).range)
    (fun y => ht _) ?_ (fun _ _ _ _ _ _ => Subgroup.mul_mem _) (fun _ _ _ => Subgroup.inv_mem _) x
  intro i
  apply normal_of_square
  · rw [T.square, T.coord]; apply ht
  rintro _ ⟨a, rfl⟩
  refine column_induction β (p := fun b => T.lift (C.L.index i) * principal T b *
    (T.lift (C.L.index i))⁻¹ ∈ (principal T).range)
    (by rw [map_one, mul_one, mul_inv_cancel]; exact (principal T).range.one_mem) ?_ ?_ a
  · intro b c hb hc
    rw [map_mul]
    simpa only [mul_assoc, inv_mul_cancel_left] using (principal T).range.mul_mem hb hc
  · intro b v
    obtain ⟨j, rfl⟩ := C.L.index.surjective b
    rw [principal_reflect h]
    exact ⟨_, rfl⟩

/-- An invariant endomorphism kills each coroot column because its own reflection
inverts the column, and the principal units have no two-torsion when there is a root. -/
theorem invariant_trivial {n : ℕ} (hp : WaldspurgerGood n (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ n) (N : (I → B'.principalUnits) →* (I → B'.principalUnits))
    (hi : ∀ (x : m.M) a b, principal T b = m.φ x * principal T a * (m.φ x)⁻¹ → N b = N a)
    (a : I → B'.principalUnits) : N a = 1 := by
  refine column_induction β (p := fun a => N a = 1) (map_one N)
    (fun x y hx hy => by rw [map_mul, hx, hy, one_mul]) ?_ a
  intro b v
  have hn := (hp.1.coprime_iff_not_dvd.mpr (not_dvd_two_of_good hp hr b)).symm
  obtain ⟨j, rfl⟩ := C.L.index.surjective b
  obtain ⟨x, -, hx, -⟩ := m.lift j
  have he := principal_reflect h j j v
  rw [column_neg _ _ (reflection_index C j j)] at he
  have he' := hi x _ _ (by rw [hx]; exact he.symm)
  rw [map_inv] at he'
  apply (principal_pow (I := I) (B' := B') hn).injective
  simp only [pow_two, one_mul]
  exact (inv_eq_iff_mul_eq_one).mp he'

end Langlands.Endoscopy.Weighted.Facet.CoverComparison
