import Langlands.Stabilization.Descent.DescentCycleTransport
import Mathlib.RingTheory.Flat.Basic

/-! # Transport of actual twist cycles -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Pointwise

namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableParameters TwistedElliptic.EndoscopicTorus Endoscopy.Nonstandard
open Nonstandard Nonstandard.Bound DescentRank DescentStrict DescentGeometry

namespace CycleTransport

/-- Match two enumerations by equality in their common range. -/
private theorem matchRange {X Y Z : Type} {f : X → Z} {g : Y → Z}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : Set.range f = Set.range g) :
    ∃ e : X ≃ Y, ∀ x, g (e x) = f x := by
  have hex (x : X) : ∃ y, g y = f x := h.le (Set.mem_range_self x)
  choose e he using hex
  have hi : Function.Injective e := fun x y heq => hf (by rw [← he, ← he y, heq])
  have hs : Function.Surjective e := by
    intro y
    obtain ⟨x, hx⟩ := h.ge (Set.mem_range_self y)
    exact ⟨x, hg ((he x).trans hx)⟩
  exact ⟨Equiv.ofBijective e ⟨hi, hs⟩, he⟩

private theorem profile_congr {X Y : Type} (b : X → ℚ) (c : Y → ℚ) (e : X ≃ Y)
    (h : ∀ x, c (e x) = b x) (k : Kind) : Profile b k ↔ Profile c k := by
  have two (n m : ℕ) (r : ℚ) : TwoScales b n m r ↔ TwoScales c n m r := by
    unfold TwoScales
    rw [Nat.card_congr e]
    apply and_congr_right
    intro _
    apply exists_congr
    intro a
    have ec : {x // b x = r * a} ≃ {y // c y = r * a} :=
      e.subtypeEquiv (fun x => by rw [h])
    rw [Nat.card_congr ec, ← e.exists_congr_right, ← e.forall_congr_right]
    simp only [h]
  cases k with
  | identity =>
    change (∀ x y, b x = b y) ↔ ∀ x y, c x = c y
    simp only [← e.forall_congr_right, h]
  | BC n | CB n => exact and_congr_right (fun _ => two _ _ _)
  | F4 | G2 => exact two _ _ _

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
  {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
  {W : Row P p T} {i j : Vertex B}

private theorem perm_commute (hW : W.Realized) (σ : Gal F) : Commute (W.gal σ) W.twist :=
  Equiv.ext (hW.commute σ)

private theorem scale_gal (hW : W.Realized) (σ : Gal F) (x : B.datum.I) :
    T.b ((B.pin.galoisAction σ).indexEquiv x) = T.b x := by
  have act (D : BasedDatum) (a : D.datum.Aut) (y : D.I) :
      a.weightEquiv.baseChange ℤ ℚ _ _ (ratMap D.X (D.datum.root y)) =
        ratMap D.X (D.datum.root (a.indexEquiv y)) :=
    congrArg (ratMap D.X) (a.toHom.root_weightMap_apply _ _ y)
  have eq := (T.galois σ).2.2.1 (ratMap B.datum.X (B.datum.datum.root x))
  rw [(T.roots x).2, map_smul, act G.datum (G.pin.galoisAction σ) (T.τ x),
    act B.datum (B.pin.galoisAction σ) x, (T.roots _).2] at eq
  erw [hW.gal_match σ x] at eq
  have hn (y : G.datum.I) : ratMap G.datum.X (G.datum.datum.root y) ≠ 0 := by
    have hinj : Function.Injective (ratMap G.datum.X) :=
      Module.Flat.tensorProduct_mk_injective ℤ G.datum.X ℚ
    rw [← map_zero (ratMap G.datum.X)]
    exact hinj.ne (G.datum.datum.ne_zero y)
  exact smul_left_injective ℚ (hn _) eq.symm

/-- The integer shifting a chosen lift can depend on the simple vertex. -/
private theorem support_profile (hW : W.Realized) (σ : Gal F)
    (hij : componentSet j = (B.pin.galoisAction σ).indexEquiv '' componentSet i) :
    W.support j = W.gal σ '' W.support i ∧
      ∀ k : Kind, Profile (scales T i) k ↔ Profile (scales T j) k := by
  let f (x : component i) := (B.pin.galoisAction σ).indexEquiv x.val.val
  let g (y : component j) := y.val.val
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (Subtype.ext ((B.pin.galoisAction σ).indexEquiv.injective h))
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hr : Set.range f = Set.range g := by
    unfold componentSet at hij
    rw [Set.image_eq_range, Set.image_eq_range (fun x : Vertex B => x.val) (component i),
      ← Set.range_comp] at hij
    exact hij.symm
  obtain ⟨e, he⟩ := matchRange hf hg hr
  change ∀ x : component i, (e x).val.val = (B.pin.galoisAction σ).indexEquiv x.val.val at he
  refine ⟨?_, profile_congr _ _ e (fun x => ?_)⟩
  · have shift (x : component i) : ∃ m : ℤ, ∀ n : ℤ,
        W.gal σ ((W.twist ^ n) (W.ambient x.val.val)) =
          (W.twist ^ (n + m)) (W.ambient (e x).val.val) := by
      obtain ⟨m, hm⟩ := hW.gal_left σ x.val.val
      refine ⟨m, fun n => ?_⟩
      rw [← Equiv.Perm.mul_apply, ((perm_commute hW σ).zpow_right n).eq,
        Equiv.Perm.mul_apply, ← hm, he, zpow_add, Equiv.Perm.mul_apply]
    apply Set.Subset.antisymm
    · rintro _ ⟨y, n, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective y
      obtain ⟨m, hm⟩ := shift x
      exact ⟨_, ⟨x, n - m, rfl⟩, by rw [hm, sub_add_cancel]⟩
    · rintro _ ⟨_, ⟨x, n, rfl⟩, rfl⟩
      obtain ⟨m, hm⟩ := shift x
      exact ⟨e x, n + m, (hm n).symm⟩
  · unfold scales
    rw [he, scale_gal hW]

variable {D : Cycle W i} {E : Cycle W j}

private theorem cycle_equiv (hW : W.Realized) (hD : D.Valid) (hE : E.Valid) (σ : Gal F)
    (hs : W.support j = W.gal σ '' W.support i) :
    ∃ e : D.R.Ω ≃ E.R.Ω, (∀ u, E.roots (e u) = D.roots u) ∧
      (∀ (τ : Gal F) u, e (τ • u) = τ • e u) ∧
      (∀ u, E.R.mass (e u) = D.R.mass u) ∧ e (σ • D.R.cycle) = E.R.cycle := by
  have h1 := Set.injOn_univ.mp hD.cycles.injOn
  have h2 := Set.injOn_univ.mp hE.cycles.injOn
  have hr := hD.cycles.image_eq.trans hE.cycles.image_eq.symm
  rw [Set.image_univ, Set.image_univ] at hr
  obtain ⟨e, he⟩ := matchRange h1 h2 hr
  refine ⟨e, he, ?_, ?_, ?_⟩
  · intro τ u
    apply h2
    rw [he, hD.gal, hE.gal, he]
  · intro u
    rw [hE.mass, he, hD.mass]
  · have hj : W.ambient j.val ∈ W.support j :=
      ⟨⟨j, Relation.EqvGen.refl j⟩, 0, by rw [zpow_zero]; rfl⟩
    have ha : W.ambient j.val ∈ W.reduced :=
      Submodule.subset_span (Set.mem_image_of_mem _ (hW.active j.val))
    apply ((hE.partition _).mp ha).unique _ (hE.support hj)
    rw [he, hD.gal]
    rw [hs] at hj
    exact Set.image_mono hD.support hj

/-! ## Transport of the selected absolute factor -/

private theorem cartan_geom (W : Row P p T) (a b : W.frame.T.OrbitRoot) :
    W.cartan a b = W.geom.P.pairing (W.index.symm a) (W.index.symm b) := by
  change _ = W.geom.P.toLinearMap (W.geom.P.root (W.geom.idx a.toRoot))
    (W.geom.P.coroot (W.geom.idx b.toRoot))
  rw [W.geom.root_idx, W.geom.coroot_idx, W.geom.toLinearMap_eq]
  rfl

private theorem twist_cartan (W : Row P p T) (a b : W.frame.T.OrbitRoot) :
    W.cartan (W.twist a) (W.twist b) = W.cartan a b := by
  have hi (x : W.frame.T.OrbitRoot) : W.index.symm (W.twist x) = W.geom.σ (W.index.symm x) :=
    W.index.symm_apply_apply _
  rw [cartan_geom, cartan_geom, hi, hi]
  simpa only [pow_one] using! W.geom.twist.pairing_σ 1 (W.index.symm a) (W.index.symm b)

private theorem invariant_zpow {X Y : Type} (f : X → X → Y) (u : Equiv.Perm X)
    (h : ∀ a b, f (u a) (u b) = f a b) (n : ℤ) (a b : X) :
    f ((u ^ n) a) ((u ^ n) b) = f a b := by
  refine zpow_induction_left (g := u) (P := fun q => f (q a) (q b) = f a b)
    rfl (fun q hq => (h (q a) (q b)).trans hq) (fun q hq => ?_) n
  have hi := h (u.symm (q a)) (u.symm (q b))
  rw [u.apply_symm_apply, u.apply_symm_apply] at hi
  exact hi.symm.trans hq

private theorem twist_reduced (hW : W.Realized) (n : ℤ) (a : W.frame.T.OrbitRoot) :
    (W.twist ^ n) a ∈ W.reduced ↔ a ∈ W.reduced := by
  have h (b : W.frame.T.OrbitRoot) : (W.twist b).toRoot.restricted = b.toRoot.restricted := by
    change resCh (W.twist b).α = resCh b.α
    rw [hW.twist_root, resCh_twist]
  change ((W.twist ^ n) a).toRoot.restricted ∈ W.lattice W.first ↔ _
  rw [invariant_zpow (fun x _ => x.toRoot.restricted) W.twist (fun x _ => h x) n a a]
  rfl

private theorem sweep_reduced (hW : W.Realized) {S : Set W.frame.T.OrbitRoot}
    (hS : W.IsFactor S) : W.sweep S ⊆ W.reduced := by
  obtain ⟨x, hx, rfl⟩ := hS
  rintro _ ⟨y, hy, n, rfl⟩
  apply (twist_reduced hW n y).mpr
  cases hy with
  | refl => exact hx
  | tail _ h => exact h.2.1

/-- The known enumeration of all sweeps suffices to see Galois stability. -/
private theorem gal_reduced (hW : W.Realized) (hD : D.Valid) (σ : Gal F)
    (a : W.frame.T.OrbitRoot) : W.gal σ a ∈ W.reduced ↔ a ∈ W.reduced := by
  have maps (τ : Gal F) : Set.MapsTo (W.gal τ) W.reduced W.reduced := by
    intro b hb
    obtain ⟨u, hu, _⟩ := (hD.partition b).mp hb
    have h : W.gal τ b ∈ D.roots (τ • u) := by
      rw [hD.gal]
      exact Set.mem_image_of_mem _ hu
    obtain ⟨S, hS, hs⟩ := hD.cycles.mapsTo (Set.mem_univ (τ • u))
    rw [← hs] at h
    exact sweep_reduced hW hS h
  refine ⟨fun h => ?_, fun h => maps σ h⟩
  have hi := maps σ⁻¹ h
  rwa [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply] at hi

/-- For a symmetric relation, the image of a connected component is the
component of any vertex in the image. -/
private theorem reach_image {X : Type} (r : X → X → Prop) (hs : ∀ a b, r a b → r b a)
    (q : Equiv.Perm X) (hq : ∀ a b, r (q a) (q b) ↔ r a b) {x y : X}
    (hxy : Relation.ReflTransGen r y (q x)) :
    {z | Relation.ReflTransGen r y z} = q '' {z | Relation.ReflTransGen r x z} := by
  let _ : Std.Symm r := ⟨hs⟩
  have hi (a b : X) : r a b → r (q.symm a) (q.symm b) := by
    rw [← hq (q.symm a) (q.symm b), q.apply_symm_apply, q.apply_symm_apply]
    exact id
  apply Set.Subset.antisymm
  · intro z hz
    have ht := ((Relation.ReflTransGen.stdSymm (r := r)).symm _ _ hxy).trans hz
    have hl : Relation.ReflTransGen r (q.symm (q x)) (q.symm z) :=
      Relation.ReflTransGen.lift (r := r) (p := r) q.symm hi _ _ ht
    rw [q.symm_apply_apply] at hl
    exact ⟨_, hl, q.apply_symm_apply z⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hxy.trans (Relation.ReflTransGen.lift (r := r) (p := r) q
      (fun a b => (hq a b).mpr) _ _ hz)

private theorem factor_image (hW : W.Realized) (hD : D.Valid) (hE : E.Valid) (σ : Gal F)
    (he : W.sweep E.factor = W.gal σ '' W.sweep D.factor) :
    ∃ n : ℤ, E.factor = (W.twist ^ n) '' (W.gal σ '' D.factor) := by
  let r (a b : W.frame.T.OrbitRoot) := a ∈ W.reduced ∧ b ∈ W.reduced ∧ W.cartan a b ≠ 0
  have hs (a b) (h : r a b) : r b a := by
    refine ⟨h.2.1, h.1, fun heq => h.2.2 ?_⟩
    rw [cartan_geom] at heq ⊢
    exact RootPairing.pairing_eq_zero_iff'.mp heq
  obtain ⟨x, _, hx⟩ := hD.factor
  obtain ⟨y, _, hy⟩ := hE.factor
  have hx' : x ∈ D.factor := by rw [hx]; exact Relation.ReflTransGen.refl
  have hmem : W.gal σ x ∈ W.sweep E.factor := by
    rw [he]
    exact Set.mem_image_of_mem _ ⟨x, hx', 0, by rw [zpow_zero]; rfl⟩
  obtain ⟨z, hz, m, hm⟩ := hmem
  let q := (W.twist ^ (-m)) * W.gal σ
  have hq (a b) : r (q a) (q b) ↔ r a b := by
    unfold q r
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, twist_reduced hW, twist_reduced hW,
      gal_reduced hW hD, gal_reduced hW hD, invariant_zpow W.cartan W.twist (twist_cartan W),
      hW.gal_cartan]
  have hxy : Relation.ReflTransGen r y (q x) := by
    have eq : q x = z := by
      unfold q
      rw [Equiv.Perm.mul_apply, ← hm, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel,
        zpow_zero, Equiv.Perm.one_apply]
    rw [eq]
    rw [hy] at hz
    exact hz
  refine ⟨-m, ?_⟩
  rw [hx, hy, Set.image_image]
  exact reach_image r hs q hq hxy

/-! ## The invariants of a factor -/

/-- A permutation commuting with the twist preserves setwise returns and
conjugates the first returns on the two factors. -/
private theorem return_data (hD : D.Valid) (hE : E.Valid) (q : Equiv.Perm W.frame.T.OrbitRoot)
    (hq : E.factor = q '' D.factor) (hc : Commute q W.twist) :
    E.R.period = D.R.period ∧ Nat.card E.factor = Nat.card D.factor ∧
      orderOf E.simple = orderOf D.simple := by
  have swap (m : ℕ) : (W.twist ^ m) '' (q '' D.factor) = q '' ((W.twist ^ m) '' D.factor) := by
    rw [Set.image_image, Set.image_image]
    change ((W.twist ^ m) * q) '' D.factor = (q * (W.twist ^ m)) '' D.factor
    rw [(hc.pow_right m).eq]
  have hdvd (m : ℕ) : E.R.period ∣ m ↔ D.R.period ∣ m := by
    rw [← hE.period, ← hD.period, hq, swap, Set.image_eq_image q.injective]
  have hp := Nat.dvd_antisymm ((hdvd _).mpr (dvd_refl _)) ((hdvd _).mp (dvd_refl _))
  have hq' (a : W.frame.T.OrbitRoot) : a ∈ D.factor ↔ q a ∈ E.factor := by
    rw [hq]
    exact ⟨Set.mem_image_of_mem _, fun ⟨b, hb, h⟩ => q.injective h ▸ hb⟩
  let e : D.factor ≃ E.factor := q.subtypeEquiv hq'
  have conj : E.turn = e.permCongrHom D.turn := by
    apply Equiv.ext
    intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    change E.turn (e a) = e (D.turn (e.symm (e a)))
    rw [e.symm_apply_apply]
    apply Subtype.ext
    rw [hE.turn, hp]
    change (W.twist ^ D.R.period) (q a.val) = q (D.turn a).val
    rw [hD.turn, ← Equiv.Perm.mul_apply, ← (hc.pow_right _).eq, Equiv.Perm.mul_apply]
  refine ⟨hp, (Nat.card_congr e).symm, ?_⟩
  rw [← hE.order, ← hD.order, conj, MulEquiv.orderOf_eq]

private theorem diagram_size {I : Type} {C : I → I → ℤ} {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ}
    (h : Diagram C M) : Nat.card I = m := by
  obtain ⟨e, _⟩ := h
  rw [Nat.card_congr e, Nat.card_fin]

/-- In rank `r`, the type A dimension is `r*(r+2)` and the type D
dimension is `r*(2*r-1)`. They differ for every allowed D rank. -/
private theorem shape_data {I : Type} {C : I → I → ℤ} {o r d : ℕ} {H : Shape}
    (h : HasShape C o H) (hr : Nat.card I = r) (hd : H.dim = d) :
    match H with
    | .evenA m => r = 2*m ∧ d = r*(r+2)
    | .oddA m => 2 ≤ m ∧ r = 2*m-1 ∧ d = r*(r+2)
    | .orthogonal m => r = m ∧ d ≠ r*(r+2) ∧ d = r*(2*r-1) ∧ o = 2
    | .exceptional => d ≠ r*(r+2) ∧ d ≠ r*(2*r-1)
    | .triality => d ≠ r*(r+2) ∧ d = r*(2*r-1) ∧ o = 3 := by
  subst r d
  cases H with
  | evenA m =>
    obtain ⟨_, hm, _⟩ := h
    simp only [Shape.dim, diagram_size hm, true_and]
    ring_nf
    omega
  | oddA m =>
    obtain ⟨hl, hm, _⟩ := h
    refine ⟨hl, diagram_size hm, ?_⟩
    rw [diagram_size hm]
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Shape.dim, show 2 * (2+a) - 1 = 3 + 2*a by omega]
    ring_nf
    omega
  | orthogonal m =>
    obtain ⟨hl, hm, ho⟩ := h
    simp only [Shape.dim, diagram_size hm, ho, true_and, and_true]
    exact (Nat.mul_lt_mul_of_pos_left (by omega : m + 2 < 2*m - 1) (by omega)).ne'
  | exceptional =>
    obtain ⟨hm, _⟩ := h
    simp only [diagram_size hm, Shape.dim]
    decide
  | triality =>
    obtain ⟨hm, ho⟩ := h
    simp only [diagram_size hm, Shape.dim, ho]
    decide

private theorem shape_unique {I J : Type} {C : I → I → ℤ} {C' : J → J → ℤ} {o o' : ℕ}
    {H K : Shape} (h : HasShape C o H) (h' : HasShape C' o' K)
    (hr : Nat.card I = Nat.card J) (hd : H.dim = K.dim) (ho : o = o') : H = K := by
  subst o'
  have ha := shape_data h hr hd
  have hb := shape_data h' rfl rfl
  cases H <;> cases K <;> dsimp only at ha hb <;> first | rfl | omega | (congr 1; omega)

private theorem same_host (hD : D.Valid) (hE : E.Valid)
    (hm : E.R.mass E.R.cycle = D.R.mass D.R.cycle)
    (hp : E.R.period = D.R.period) (hf : Nat.card E.factor = Nat.card D.factor)
    (ho : orderOf E.simple = orderOf D.simple) : E.R.host = D.R.host := by
  rw [E.R.weight, D.R.weight, hp] at hm
  have hd := Nat.eq_of_mul_eq_mul_left D.R.period_pos hm
  have hr : Nat.card E.base = Nat.card D.base := by
    have h := hE.dim.trans (hd.trans hD.dim.symm)
    rw [hf] at h
    exact Nat.add_left_cancel h
  exact shape_unique hE.shape hD.shape hr hd ho

/-! ## Stabilizers and saturation -/

private theorem full_orbit {M X Y : Type} [Group M] [MulAction M X] [MulAction M Y]
    (e : X ≃ Y) (he : ∀ (τ : M) u, e (τ • u) = τ • e u) (x : X) :
    (∀ y, y ∈ MulAction.orbit M (e x)) ↔ ∀ u, u ∈ MulAction.orbit M x := by
  rw [← e.forall_congr_right]
  simp only [MulAction.mem_orbit_iff, ← he, e.injective.eq_iff]

omit [NumberField F] in
private theorem reduction_data {R : Reduction i} {S : Reduction j} (σ : Gal F)
    (hij : componentSet j = (B.pin.galoisAction σ).indexEquiv '' componentSet i)
    (e : R.Ω ≃ S.Ω) (he : ∀ (τ : Gal F) u, e (τ • u) = τ • e u)
    (hc : e (σ • R.cycle) = S.cycle)
    (hp : S.period = R.period) (hh : S.host = R.host) (ht : S.total = R.total) :
    S.copies = R.copies ∧ ∀ k n, S.Saturated k n ↔ R.Saturated k n := by
  have hu : fixer j = (fixer i).map (MulAut.conj σ).toMonoidHom := by
    let _ := rootAction B
    change componentSet j = σ • componentSet i at hij
    change MulAction.stabilizer (Gal F) (componentSet j) = _
    rw [hij]
    exact MulAction.stabilizer_smul_eq_stabilizer_map_conj σ (componentSet i)
  have hv : MulAction.stabilizer (Gal F) S.cycle =
      (MulAction.stabilizer (Gal F) R.cycle).map (MulAut.conj σ).toMonoidHom := by
    rw [← hc, ← MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    ext τ
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← he, e.injective.eq_iff]
  have hf : fixer j = MulAction.stabilizer (Gal F) S.cycle ↔
      fixer i = MulAction.stabilizer (Gal F) R.cycle := by
    rw [hu, hv]
    exact (Subgroup.map_injective (f := (MulAut.conj σ).toMonoidHom)
      (MulAut.conj σ).injective).eq_iff
  have ho : (∀ a, a ∈ MulAction.orbit (Gal F) S.cycle) ↔
      ∀ a, a ∈ MulAction.orbit (Gal F) R.cycle := by
    rw [← hc, full_orbit e he, MulAction.orbit_smul]
  constructor
  · unfold Reduction.copies
    rw [hu, hv]
    exact Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj σ).toMonoidHom)
      _ _ (MulAut.conj σ).injective
  · intro k n
    unfold Reduction.Saturated
    rw [ht, ho, hp, hf, hh]

end CycleTransport

open CycleTransport

/-- The actual root sets canonically match the cycles, while the chosen
factor is determined only up to translating it inside its cycle. -/
theorem descentCycleTransport : DescentCycleTransportStatement := by
  intro F _ _ V A P p G B T W hW i j σ hij
  obtain ⟨hs, hk⟩ := support_profile hW σ hij
  refine ⟨hs, hk, ?_⟩
  intro D E hD hE
  obtain ⟨e, he, heq, hm, hc⟩ := cycle_equiv hW hD hE σ hs
  have hsw : W.sweep E.factor = W.gal σ '' W.sweep D.factor := by
    rw [← hE.cycle, ← hD.cycle, ← hc, he, hD.gal]
  obtain ⟨n, hn⟩ := factor_image hW hD hE σ hsw
  let q := (W.twist ^ n) * W.gal σ
  have hq : E.factor = q '' D.factor := by
    rw [hn, Set.image_image]
    rfl
  have comm : Commute q W.twist :=
    (Commute.self_zpow W.twist n).symm.mul_left (perm_commute hW σ)
  obtain ⟨hp, hf, ho⟩ := return_data hD hE q hq comm
  have hw : E.R.mass E.R.cycle = D.R.mass D.R.cycle := by
    rw [← hc, hm, D.R.invariant]
  have hh := same_host hD hE hw hp hf ho
  have ht := hE.total.trans hD.total.symm
  obtain ⟨hd, hsat⟩ := reduction_data (R := D.R) (S := E.R) σ hij e heq hc hp hh ht
  exact ⟨⟨e, he, heq, hm, hc⟩, ⟨n, hn⟩, hp, hh, hd, ht, hsat⟩

end Langlands.Stabilization.Descent
