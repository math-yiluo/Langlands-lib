import Langlands.Stabilization.Descent.DescentReturn
import Langlands.Stabilization.Descent.DescentInvolutionProof
import Langlands.LinearAlgebra.CartanDNumbering
import Langlands.LinearAlgebra.CartanE6Root
import Langlands.LinearAlgebra.RootDatumPathUniqueness

/-! # Simple orbits and restrictions for a first return -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open DescentRank DescentGeometry

namespace DescentGeometry

section Diagrams

variable {I L : Type} {n m : ℕ} {C : I → I → ℤ} {δ : Equiv.Perm I} {f : I → L}

private theorem numberDiagram {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.IsSymm)
    (h : Diagram C M) (hne : δ ≠ 1) (hp : ∀ i j, C (δ i) (δ j) = C i j) :
    (∀ i j, C i j = C j i) ∧ ∃ (e : I ≃ Fin n) (σ : Equiv.Perm (Fin n)),
      (∀ i j, C i j = M (e i) (e j)) ∧ (∀ i, e (δ i) = σ (e i)) ∧
      σ ≠ 1 ∧ orderOf σ = orderOf δ ∧ (∀ i j, M (σ i) (σ j) = M i j) := by
  obtain ⟨e, he⟩ := h
  change ∀ i j, C i j = M (e i) (e j) at he
  refine ⟨fun i j => by rw [he, he]; exact hM.apply _ _, e, e.permCongrHom δ, he, ?_, ?_, ?_, ?_⟩
  · intro i
    change e (δ i) = e (δ (e.symm (e i)))
    rw [e.symm_apply_apply]
  · exact fun hh => hne (e.permCongrHom.injective (hh.trans (map_one _).symm))
  · exact orderOf_injective e.permCongrHom.toMonoidHom e.permCongrHom.injective δ
  · intro i j
    change M (e (δ (e.symm i))) (e (δ (e.symm j))) = M i j
    rw [← he, hp, he, e.apply_symm_apply, e.apply_symm_apply]

/-- Representatives meeting every orbit in at most two steps. -/
private theorem countRestrictions (hf : ∀ i, f (δ i) = f i) (e : I ≃ Fin n)
    {σ : Equiv.Perm (Fin n)} (he : ∀ i, e (δ i) = σ (e i)) (v : Fin m → Fin n)
    (hv : ∀ i, ∃ j, i = v j ∨ σ i = v j ∨ σ (σ i) = v j) :
    (Set.range f).ncard ≤ m := by
  let g (j : Fin m) := f (e.symm (v j))
  have h : Set.range f ⊆ Set.range g := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hv (e i)
    refine ⟨j, ?_⟩
    rcases hj with hj | hj | hj <;> simp only [g, ← hj, ← he, e.symm_apply_apply, hf]
  apply (Set.ncard_le_ncard h (Set.finite_range _)).trans
  rw [← Set.image_univ]
  simpa only [Set.ncard_univ, Nat.card_fin] using
    (Set.ncard_image_le (f := g) (Set.finite_univ : (Set.univ : Set (Fin m)).Finite))

private theorem pathRestrictions (h : Diagram C (CartanMatrix.A n)) (hne : δ ≠ 1)
    (hp : ∀ i j, C (δ i) (δ j) = C i j) (hf : ∀ i, f (δ i) = f i)
    (hm : m ≤ n) (hn : n ≤ 2*m) :
    (∀ i j, C i j = C j i) ∧ (Set.range f).ncard ≤ m ∧
    (n = 2*m → ∀ i, δ i ≠ i) ∧ (∀ i j, δ i = i → δ j = j → i = j) ∧
    (n = 2*m-1 → ∀ i, δ i ≠ i → C i (δ i) = 0) := by
  obtain ⟨hs, e, σ, he, eq, hσ, _, hc⟩ := numberDiagram (CartanMatrix.A_isSymm _) h hne hp
  have step (j : ℕ) (hj : j + 1 < n) :
      (σ ⟨j, by omega⟩).val + 1 = (σ ⟨j + 1, hj⟩).val ∨
      (σ ⟨j + 1, hj⟩).val + 1 = (σ ⟨j, by omega⟩).val := by
    have ha := hc ⟨j, by omega⟩ ⟨j + 1, hj⟩
    by_contra hadj
    have hij : (⟨j, by omega⟩ : Fin n) ≠ ⟨j + 1, hj⟩ := by simp [Fin.ext_iff]
    simp [CartanMatrix.A, hij, σ.injective.ne hij, hadj] at ha
  rcases LinearAlgebra.RootDatumPathWeights.walk_eq_id_or_rev σ σ.injective step with hid | hr
  · exact (hσ (Equiv.ext fun i => Fin.ext (hid i))).elim
  have rev (i : I) : (e (δ i)).val = n - 1 - (e i).val := by rw [eq, hr]
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · refine countRestrictions hf e eq (fun j : Fin m => ⟨j.val, by omega⟩) fun i => ?_
    by_cases hi : i.val < m
    · exact ⟨⟨i.val, hi⟩, Or.inl rfl⟩
    · exact ⟨⟨(σ i).val, by rw [hr]; omega⟩, Or.inr (Or.inl rfl)⟩
  · intro hn' i hi
    have hri := rev i
    rw [hi] at hri
    omega
  · intro i j hi hj
    have hri := rev i
    have hrj := rev j
    rw [hi] at hri
    rw [hj] at hrj
    exact e.injective (Fin.ext (by omega))
  · intro hn' i hi
    rw [he]
    simp only [CartanMatrix.A, Matrix.of_apply, ite_eq_right (e.injective.ne (Ne.symm hi)), rev]
    exact ite_eq_right (by omega)

private theorem squareFixed {X : Type} {τ : Equiv.Perm X} (ho : orderOf τ = 2) :
    Function.Involutive τ := by
  have h := pow_orderOf_eq_one τ
  rw [ho, pow_two] at h
  exact fun i => DFunLike.congr_fun h i

private theorem forkMates {σ : Equiv.Perm (Fin n)} (hn : 4 ≤ n) (hne : σ ≠ 1)
    (h : ∀ i j, CartanMatrix.D n (σ i) (σ j) = CartanMatrix.D n i j) (ho : orderOf σ = 2) :
    (∀ i, σ i ≠ i → CartanMatrix.D n i (σ i) = 0) ∧
    (∀ i j, σ i ≠ i → σ j ≠ j → i = j ∨ σ i = j) := by
  by_cases hn' : n = 4
  · subst n
    have hc : σ 1 = 1 := CartanDNumbering.fixes_center hn σ h
    have leaf (i : Fin 4) (hi : σ i ≠ i) : i ≠ 1 ∧ σ i ≠ 1 := by
      have h1 : i ≠ 1 := by rintro rfl; exact hi hc
      exact ⟨h1, fun h2 => h1 (σ.injective (h2.trans hc.symm))⟩
    have orth : ∀ a b : Fin 4, a ≠ 1 → b ≠ 1 → b ≠ a → CartanMatrix.D 4 a b = 0 := by decide
    have pair : ∀ a b c d : Fin 4, a ≠ 1 → b ≠ 1 → c ≠ 1 → d ≠ 1 → b ≠ a → d ≠ c →
        d ≠ a → d ≠ b → a = c ∨ b = c := by decide
    refine ⟨fun i hi => orth i _ (leaf i hi).1 (leaf i hi).2 hi, ?_⟩
    intro i j hi hj
    by_cases hij : i = j
    · exact .inl hij
    by_cases h' : σ i = j
    · exact .inr h'
    exact pair i (σ i) j (σ j) (leaf i hi).1 (leaf i hi).2 (leaf j hj).1 (leaf j hj).2
      hi hj (fun he => h' (by rw [← he, squareFixed ho j])) (σ.injective.ne (Ne.symm hij))
  rcases CartanDNumbering.eq_id_or_forkSwap_of_preserves (by omega) σ h with hid | hs
  · exact (hne (Equiv.ext hid)).elim
  have moved (i : Fin n) (hi : σ i ≠ i) :
      (i.val = n - 2 ∧ (σ i).val = n - 1) ∨ (i.val = n - 1 ∧ (σ i).val = n - 2) := by
    rw [hs, CartanDNumbering.forkSwap] at hi ⊢
    rw [Equiv.swap_apply_def] at hi ⊢
    split_ifs at hi ⊢ <;> first | contradiction | (subst i; simp)
  constructor
  · intro i hi
    have hm := moved i hi
    simp only [CartanMatrix.D, Matrix.of_apply, ite_eq_right (Ne.symm hi)]
    split_ifs <;> omega
  · intro i j hi hj
    have hmi := moved i hi
    have hmj := moved j hj
    simp only [Fin.ext_iff]
    omega

private theorem threeCycle {σ : Equiv.Perm (Fin 4)} (h1 : σ 1 = 1)
    (hne : σ ≠ 1) (ho : orderOf σ = 3) :
    ∃ v : Fin 2 → Fin 4, ∀ i, ∃ j, i = v j ∨ σ i = v j ∨ σ (σ i) = v j := by
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra! h
    exact hne (Equiv.ext h)
  have h3 : σ (σ (σ x)) = x := by
    have hh := pow_orderOf_eq_one σ
    rw [ho, pow_succ, pow_two] at hh
    exact DFunLike.congr_fun hh x
  have hx1 : x ≠ 1 := by rintro rfl; exact hx h1
  have hx2 : σ x ≠ 1 := fun h => hx1 (σ.injective (h.trans h1.symm))
  have hx3 : σ (σ x) ≠ 1 := fun h => hx2 (σ.injective (h.trans h1.symm))
  have hn : σ (σ x) ≠ x := fun h => hx ((congrArg σ h.symm).trans h3)
  have all : ∀ a b c i : Fin 4, a ≠ 1 → b ≠ 1 → c ≠ 1 → b ≠ a → c ≠ a → c ≠ b →
      i = 1 ∨ i = a ∨ i = b ∨ i = c := by decide
  refine ⟨![1, x], fun i => ?_⟩
  rcases all x (σ x) (σ (σ x)) i hx1 hx2 hx3 hx hn (σ.injective.ne hx) with hi | hi | hi | hi
  · exact ⟨0, .inl hi⟩
  · exact ⟨1, .inl hi⟩
  · exact ⟨1, .inr (.inr (by rw [hi]; exact h3))⟩
  · exact ⟨1, .inr (.inl (by rw [hi]; exact h3))⟩

/-- Restriction is constant on each simple orbit. The extra information for order two
concerns fixed vertices, orthogonality, and uniqueness of a moving pair. -/
private theorem diagramBounds {H : Shape} {r : ℕ} (hs : HasShape C (orderOf δ) H)
    (hne : δ ≠ 1) (hp : ∀ i j, C (δ i) (δ j) = C i j) (hf : ∀ i, f (δ i) = f i)
    (hr : r ≤ (Set.range f).ncard) :
    rankRoom r H ∧ ((H = .triality ∧ orderOf δ = 3) ∨
    (orderOf δ = 2 ∧ (∀ i j, C i j = C j i) ∧
      (∀ k, H = .evenA k → ∀ i, δ i ≠ i) ∧
      (∀ k, H = .oddA k → ∀ i j, δ i = i → δ j = j → i = j) ∧
      ((∀ k, H ≠ .evenA k) → ∀ i, δ i ≠ i → C i (δ i) = 0) ∧
      (∀ k, H = .orthogonal k → ∀ i j, δ i ≠ i → δ j ≠ j → i = j ∨ δ i = j))) := by
  cases H with
  | evenA k =>
    obtain ⟨hk, h, ho⟩ := hs
    obtain ⟨sym, hc, fix, _⟩ := pathRestrictions (m := k) h hne hp hf (by omega) le_rfl
    exact ⟨hr.trans hc, .inr ⟨ho, sym, fun _ _ => fix rfl, by simp,
      fun h' => (h' k rfl).elim, by simp⟩⟩
  | oddA k =>
    obtain ⟨hk, h, ho⟩ := hs
    obtain ⟨sym, hc, _, fix, ort⟩ := pathRestrictions (m := k) h hne hp hf (by omega) (by omega)
    exact ⟨hr.trans hc, .inr ⟨ho, sym, by simp, fun _ _ => fix, fun _ => ort rfl, by simp⟩⟩
  | orthogonal k =>
    obtain ⟨hk, h, ho⟩ := hs
    obtain ⟨sym, e, σ, he, eq, hσ, horder, hc⟩ :=
      numberDiagram (CartanMatrix.D_transpose _) h hne hp
    obtain ⟨ort, pair⟩ := forkMates hk hσ hc (horder.trans ho)
    refine ⟨⟨hk, lt_of_le_of_lt hr ?_⟩, .inr ⟨ho, sym, by simp, by simp, ?_, ?_⟩⟩
    · have := Finite.of_equiv _ e.symm
      have hk' : (Set.univ : Set I).ncard = k := by
        rw [Set.ncard_univ, Nat.card_congr e, Nat.card_fin]
      rw [← Set.image_univ, ← hk']
      apply lt_of_le_of_ne (Set.ncard_image_le (Set.finite_univ))
      intro hcard
      have hi := Set.injOn_of_ncard_image_eq hcard Set.finite_univ
      exact hne (Equiv.ext fun i => hi (Set.mem_univ _) (Set.mem_univ _) (hf i))
    · intro _ i hi
      rw [he, eq]
      exact ort _ (eq i ▸ e.injective.ne hi)
    · intro _ _ i j hi hj
      have hb := pair (e i) (e j) (eq i ▸ e.injective.ne hi) (eq j ▸ e.injective.ne hj)
      rwa [← eq, e.injective.eq_iff, e.injective.eq_iff] at hb
  | exceptional =>
    obtain ⟨h, ho⟩ := hs
    obtain ⟨sym, e, σ, he, eq, hσ, _, hc⟩ := numberDiagram (CartanMatrix.E_isSymm _) h hne hp
    rcases CartanE6Root.eq_id_or_symmetry_of_preserves σ hc with hid | hsym
    · exact (hσ (Equiv.ext hid)).elim
    have arms : σ = CartanE6Root.symmetry := Equiv.ext hsym
    subst σ
    refine ⟨hr.trans (countRestrictions hf e eq ![0, 1, 2, 3] ?_),
      .inr ⟨ho, sym, by simp, by simp, ?_, by simp⟩⟩
    · decide
    · intro _ i hi
      have horth : ∀ a : Fin 6, CartanE6Root.symmetry a ≠ a →
          CartanMatrix.E 6 a (CartanE6Root.symmetry a) = 0 := by decide
      rw [he, eq]
      exact horth _ (eq i ▸ e.injective.ne hi)
  | triality =>
    obtain ⟨h, ho⟩ := hs
    obtain ⟨_, e, σ, _, eq, hσ, horder, hc⟩ :=
      numberDiagram (CartanMatrix.D_transpose _) h hne hp
    obtain ⟨v, hv⟩ :=
      threeCycle (CartanDNumbering.fixes_center (by decide) σ hc) hσ (horder.trans ho)
    exact ⟨hr.trans (countRestrictions hf e eq v hv), .inl ⟨rfl, ho⟩⟩

end Diagrams

section Restriction

open Global GroupScheme GeometricCoefficients StableParameters TwistedElliptic GeometricRoot
open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound EndoscopicTorus DescentStrict
open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
  {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
  {W : Row P p T} {i : Vertex B} {D : Cycle W i}

local notation "Ω" => W.frame.T.OrbitRoot

private theorem copiesPositive (D : Cycle W i) : 0 < D.R.copies := by
  let _ := rootAction B
  have hm : componentSet i ∈ copyOrbit D.R := MulAction.mem_orbit_self _
  exact (D.copies.equiv.symm ⟨_, hm⟩).pos

private theorem rankFromBase (hD : D.Valid) :
    D.R.copies * Nat.card (component i) ≤
      (Set.range fun a : D.base => a.val.toRoot.restricted).ncard := by
  have : Finite Ω := Finite.of_equiv _ W.index
  let f (a : D.base) := a.val.toRoot.restricted
  let r : Ch W.frame.T.R.T →ₗ[ℤ] Ch W.frame.T.Usc := AddMonoidHom.toIntLinearMap
    { toFun := resCh (T := W.frame.T)
      map_zero' := by simp [resCh]
      map_add' := resCh_add }
  have hs : r '' (D.datum.root '' (D.basis.support : Set D.factor)) ⊆ Set.range f := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨⟨x.val, by rw [hD.basis]; exact ⟨x, hx, rfl⟩⟩, ?_⟩
    rw [hD.root]
    rfl
  have hle : W.lattice D.factor ≤ Submodule.span ℤ (Set.range f) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    let a : D.factor := ⟨x, hx⟩
    have ha : D.datum.root a ∈
        Submodule.span ℤ (D.datum.root '' (D.basis.support : Set D.factor)) := by
      rw [D.basis.span_int_root_support]
      exact Submodule.subset_span (Set.mem_range_self a)
    have hh := Submodule.apply_mem_span_image_of_mem_span r ha
    rw [hD.root] at hh
    exact Submodule.span_mono hs hh
  have := Module.Finite.span_of_finite ℤ (Set.finite_range f)
  exact hD.rank.trans ((Submodule.finrank_mono hle).trans
    (finrank_span_le_ncard _ (Set.finite_range f)))

private theorem restrictTwist (hW : W.Realized) (n : ℕ) (a : Ω) :
    ((W.twist ^ n) a).toRoot.restricted = a.toRoot.restricted := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
    change resCh (W.twist _).α = resCh _
    rw [hW.twist_root, resCh_twist]

private theorem indexPower (W : Row P p T) (n : ℕ) (a : W.frame.T.OrbitRoot) :
    W.index.symm ((W.twist ^ n) a) = (W.geom.twist.σ ^ n) (W.index.symm a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi (b : W.frame.T.OrbitRoot) :
        W.index.symm (W.twist b) = W.geom.twist.σ (W.index.symm b) :=
      W.index.symm_apply_apply _
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hi, ih]

private theorem geomPair (W : Row P p T) (a b : W.frame.T.OrbitRoot) :
    W.cartan a b = W.geom.P.pairing (W.index.symm a) (W.index.symm b) := by
  change _ = W.geom.P.toLinearMap (W.geom.P.root (W.geom.idx a.toRoot))
    (W.geom.P.coroot (W.geom.idx b.toRoot))
  rw [W.geom.root_idx, W.geom.coroot_idx, W.geom.toLinearMap_eq]
  rfl

private theorem cartanTwist (W : Row P p T) (n : ℕ) (a b : W.frame.T.OrbitRoot) :
    W.cartan ((W.twist ^ n) a) ((W.twist ^ n) b) = W.cartan a b := by
  rw [geomPair, geomPair, indexPower, indexPower]
  exact W.geom.twist.pairing_σ n _ _

/-- If the translate of a root pairs nontrivially with it, the whole factor returns. -/
private theorem returnOfPairing (hW : W.Realized) (hD : D.Valid) (x : D.factor) (n : ℕ)
    (hn : W.cartan x.val ((W.twist ^ n) x.val) ≠ 0) : D.R.period ∣ n := by
  have : Finite Ω := Finite.of_equiv _ W.index
  let r (a b : Ω) := a ∈ W.reduced ∧ b ∈ W.reduced ∧ W.cartan a b ≠ 0
  have sym (a b : Ω) (hab : r a b) : r b a := by
    refine ⟨hab.2.1, hab.1, fun hh => hab.2.2 ?_⟩
    rw [geomPair] at hh ⊢
    exact RootPairing.pairing_eq_zero_iff'.mp hh
  let _ : Std.Symm r := ⟨sym⟩
  let q := W.twist ^ n
  have red (a : Ω) (ha : a ∈ W.reduced) : q a ∈ W.reduced := by
    change ((W.twist ^ n) a).toRoot.restricted ∈ W.lattice W.first
    rw [restrictTwist hW]
    exact ha
  have mapEdge (a b : Ω) (hab : r a b) : r (q a) (q b) :=
    ⟨red a hab.1, red b hab.2.1, fun h => hab.2.2 ((cartanTwist W n a b).symm.trans h)⟩
  obtain ⟨a, ha, he⟩ := hD.factor
  have hx : Relation.ReflTransGen r a x.val := he.subset x.property
  have hred : x.val ∈ W.reduced := by
    rcases hx.cases_tail with hh | ⟨_, _, last⟩
    · exact hh ▸ ha
    · exact last.2.1
  have hq : Relation.ReflTransGen r a (q x.val) := hx.tail ⟨hred, red _ hred, hn⟩
  apply (hD.period n).mp
  refine Set.eq_of_subset_of_ncard_le ?_ (Set.ncard_image_of_injective _ q.injective).ge
  rintro _ ⟨b, hb, rfl⟩
  rw [he] at hb ⊢
  have hxb := ((Relation.ReflTransGen.stdSymm (r := r)).symm _ _ hx).trans hb
  exact hq.trans (Relation.ReflTransGen.lift (r := r) (p := r) q mapEdge _ _ hxb)

/-- The half-period of a multipliable restriction must be one full turn. -/
private theorem shortMate (hW : W.Realized) (hD : D.Valid)
    (ho : orderOf D.turn = 2 ∨ orderOf D.turn = 3) (x : D.factor) (hs : x.val.toRoot.Short) :
    orderOf D.turn = 2 ∧ D.turn x ≠ x ∧ D.datum.pairing x (D.turn x) = -1 := by
  let t := W.geom.twist
  let j := W.index.symm x.val
  let n := t.per j / 2
  have hS : t.S j = 1 := (W.geom.short_iff _).mp hs
  obtain ⟨he, hn, hp, _⟩ := t.S_one_structure j hS
  have hc : W.cartan x.val ((W.twist ^ n) x.val) = -1 := by
    rw [geomPair, indexPower]
    exact hp
  obtain ⟨k, hk⟩ := returnOfPairing hW hD x n (by rw [hc]; decide)
  have hl : D.length x = 2*k := by
    apply Nat.eq_of_mul_eq_mul_left D.R.period_pos
    calc
      D.R.period * D.length x = x.val.toRoot.period := (hD.length x).symm
      _ = t.per j := W.geom.period_eq _
      _ = 2*n := he
      _ = D.R.period * (2*k) := by rw [hk, mul_left_comm]
  have hd : D.length x ∣ orderOf D.turn := by
    apply Function.IsPeriodicPt.minimalPeriod_dvd
    change (D.turn ^ orderOf D.turn) x = x
    rw [pow_orderOf_eq_one]; rfl
  have ht : 2 ∣ orderOf D.turn := dvd_trans (show 2 ∣ D.length x from ⟨_, hl⟩) hd
  have h2 : orderOf D.turn = 2 := by omega
  have hle := Nat.le_of_dvd (show 0 < orderOf D.turn by omega) hd
  have hk' : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hn : 0 < D.R.period * k)
  have hk1 : k = 1 := by omega
  rw [hk, hk1, mul_one] at hc
  refine ⟨h2, ?_, ?_⟩
  · intro hfix
    have h1 : D.length x = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
    omega
  · rw [hD.cartan, hD.turn]
    exact hc

private theorem fixedOfLength (x : D.factor) (hx : D.length x = 1) : D.turn x = x :=
  Function.minimalPeriod_eq_one_iff_isFixedPt.mp hx

private theorem longOfSum (hW : W.Realized) (hD : D.Valid) (x y : D.factor)
    (h : D.datum.root x = D.datum.root y + D.datum.root (D.turn y)) : x.val.toRoot.Long := by
  rw [hD.root, hD.root, hD.root, hD.turn] at h
  refine ⟨y.val.toRoot, ?_⟩
  change resCh y.val.α + resCh y.val.α = resCh x.val.α
  rw [h, resCh_add]
  exact congrArg (resCh y.val.α + ·) (restrictTwist hW D.R.period y.val).symm

set_option maxHeartbeats 1200000 in
private theorem returnBounds (hW : W.Realized) (hD : D.Valid) : D.ReturnBounds := by
  have : Finite Ω := Finite.of_equiv _ W.index
  have : D.datum.IsReduced := hD.reduced
  have hp (x y : D.base) : W.cartan (D.simple x).val (D.simple y).val = W.cartan x.val y.val := by
    rw [hD.based, hD.based, cartanTwist]
  have hf (x : D.base) : (D.simple x).val.toRoot.restricted = x.val.toRoot.restricted := by
    rw [hD.based, restrictTwist hW]
  obtain ⟨hr, hor⟩ := diagramBounds hD.shape hD.nontrivial hp
    (f := fun x : D.base => x.val.toRoot.restricted) hf (rankFromBase hD)
  have hpos := copiesPositive D
  rcases hor with ⟨ht, h3⟩ | ⟨h2, hsym, hnone, hone, hort, hpair⟩
  · refine ⟨hpos, hr, by simp [ht], ?_, by simp [ht], by simp [ht]⟩
    intro _ x hs
    have ho := hD.order.trans h3
    exact absurd (((shortMate hW hD (.inr ho) x hs).1).symm.trans ho) (by decide)
  have ho := hD.order.trans h2
  have hinv := squareFixed ho
  let e (x : D.factor) (hx : x ∈ D.basis.support) : D.base :=
    ⟨x.val, by rw [hD.basis]; exact ⟨x, hx, rfl⟩⟩
  have eq (x : D.factor) (hx : x ∈ D.basis.support) :
      (D.simple (e x hx)).val = (D.turn x).val := (hD.based _).trans (hD.turn x).symm
  have eqFix (x : D.factor) (hx : x ∈ D.basis.support) :
      D.simple (e x hx) = e x hx ↔ D.turn x = x := by
    rw [Subtype.ext_iff, eq x hx, Subtype.ext_iff (a1 := D.turn x)]
  have moves (x : D.factor) (hx : x ∈ D.basis.support) : D.turn x ∈ D.basis.support := by
    have hb := (D.simple (e x hx)).property
    rw [eq x hx, hD.basis] at hb
    obtain ⟨y, hy, hxy⟩ := hb
    exact (show y = D.turn x from Subtype.ext hxy) ▸ hy
  have hb (x : D.factor) : D.turn x ∈ D.basis.support ↔ x ∈ D.basis.support :=
    ⟨fun h => hinv x ▸ moves (D.turn x) h, moves x⟩
  have hs (x y : D.basis.support) : D.datum.pairing x.val y.val = D.datum.pairing y.val x.val := by
    rw [hD.cartan, hD.cartan]
    exact hsym (e x.val x.property) (e y.val y.property)
  have hc (x y : D.factor) : D.datum.pairing (D.turn x) (D.turn y) = D.datum.pairing x y := by
    rw [hD.cartan, hD.cartan, hD.preserves]
  obtain ⟨_, hsum, heven, horth⟩ := descentInvolution D.datum D.basis D.turn hs hinv hb hc
  have movedOrth (h : ∀ k, D.R.host ≠ .evenA k) (x : D.factor) (hx : x ∈ D.basis.support)
      (hx' : D.turn x ≠ x) : D.datum.pairing x (D.turn x) = 0 := by
    rw [hD.cartan, ← eq x hx]
    exact hort h (e x hx) ((eqFix x hx).not.mpr hx')
  refine ⟨hpos, hr, ?_, ?_, ?_, ?_⟩
  · intro k h x hx
    have hno (y : D.factor) (hy : y ∈ D.basis.support) := (eqFix y hy).not.mp (hnone k h (e y hy))
    obtain ⟨y, hy⟩ := hsum hno x (fixedOfLength x hx)
    exact longOfSum hW hD x y hy
  · intro h x hx
    obtain ⟨_, hm, hc'⟩ := shortMate hW hD (.inl ho) x hx
    exact absurd (hc'.symm.trans ((horth (movedOrth h)).1 x hm)) (by decide)
  · intro k h x y hx hy
    rw [← hD.cartan]
    refine heven ?_ x y (fixedOfLength x hx) (fixedOfLength y hy)
    intro a b ha hbb hfa hfb
    have he := hone k h (e a ha) (e b hbb) ((eqFix a ha).mpr hfa) ((eqFix b hbb).mpr hfb)
    exact Subtype.ext (congrArg (fun z : D.base => z.val) he)
  · intro k h x y _
    rw [← hD.cartan, ← hD.cartan]
    refine (horth (movedOrth (by simp [h]))).2 ?_ x y
    intro a b ha hbb hfa hfb
    rcases hpair k h (e a ha) (e b hbb) ((eqFix a ha).not.mpr hfa)
        ((eqFix b hbb).not.mpr hfb) with he | he
    · exact .inl (Subtype.ext (congrArg (fun z : D.base => z.val) he))
    · exact .inr (Subtype.ext ((eq a ha).symm.trans (congrArg (fun z : D.base => z.val) he)))

end Restriction
end DescentGeometry

/-- Rank and all-root restrictions for the first return on the selected factor. -/
theorem descentReturn : DescentReturnStatement := by
  intro F _ _ V A P p G B T W i D hW hD
  exact returnBounds hW hD

end Langlands.Stabilization.Descent
