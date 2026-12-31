import Langlands.Endoscopy.GenericIntertwining.ArchimedeanBCPullback
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFullLevi
import Langlands.Endoscopy.Classical.TitsEvenActionRelative

/-! # Type D conjugation in the archimedean Levi chart -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.ClassicalTits.Even.ArchChart

open Langlands.Shimura GenericIntertwining.ClassicalForm SplitBC Chart
open EvenOrthogonal (Cuts)
open EvenOrthogonal.MatrixModel (coord)
open EvenOrthogonal.MatrixModel.Comparison (coordEquiv coordEquiv_apply)
open Tempered.EvenSignedLift (order All)

variable {F : Type} [RCLike F]

section GeneralLinear

variable {n : ℕ} [IsModuleTopology ℝ (Mat .sp n F)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (Mat .sp n F)).IsPositive)
  {c d : Cuts n} {B : BlockMap c d} {a : Signed n}

include hp in
/-- The type D monomial matrix on the GL product with identity residual block. -/
theorem gl_intertwine (ha : BC.Corresponds B a) (x : c.Blocks F) :
    N F a * glPart c x = glPart d (act B x) * N F a := by
  have hc (l r : ℕ) (h : l = r) :
      cast (congrArg (fun j => ↥(points .sp (n - j) F)) h) 1 = 1 := by subst r; rfl
  have he := BC.ArchChart.conjugates hp ha x 1
  rw [hc _ _ ha.1] at he
  have hm := congrArg (fun g => g.val.val) (mul_inv_eq_iff_eq_mul.mp he)
  change (bcTits .sp F a).val.val * (glPart c x).val =
    (glPart d (act B x)).val * (bcTits .sp F a).val.val at hm
  have hw : (bcTits .sp F a).val.val = S F a := BC.Transporter.monomial_eq F .sp a
  rw [hw] at hm
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, ← matrix_delta, Matrix.mul_assoc, delta_comm ha,
    ← Matrix.mul_assoc, hm, Matrix.mul_assoc]

end GeneralLinear

variable {m : ℕ} {s : Bool} {c d : Cuts m}

private def InMiddle (m l : ℕ) (h : evenSO (m-l) s F)
    (X : Matrix (J (m+1)) (J (m+1)) F) : Prop :=
  (∀ i j, X (place m l i) (place m l j) = (h.val.val - 1) (coord (m-l) i) (coord (m-l) j)) ∧
    ∀ i j, X i j ≠ 0 → ∃ u v, i = place m l u ∧ j = place m l v

private theorem inMiddle (x : c.widen.Blocks F) (h : evenSO (m-c.last) s F) :
    InMiddle m c.last h ((LeviBlocks.leviHom .sp c.widen F (x, resEquiv c F h.val)).val -
      (glPart c.widen x).val) := by
  have H (i j : All c) :
      ((LeviBlocks.leviHom .sp c.widen F (x, resEquiv c F h.val)).val -
        (glPart c.widen x).val) (coord m (order c i)) (coord m (order c j)) =
      match i, j with
      | .inr u, .inr v => (h.val.val - 1) (coord (m-c.last) u) (coord (m-c.last) v)
      | _, _ => 0 := by
    rw [Matrix.sub_apply, coord_order, coord_order, glPart,
      LeviBlocks.leviHom_apply, LeviBlocks.leviHom_apply]
    rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> try exact sub_self _
    change (resEquiv c F h.val).val (center c i) (center c j) -
      (1 : G (m+1-c.widen.last) F).val (center c i) (center c j) = _
    rw [← map_one (resEquiv c F)]
    rfl
  refine ⟨fun i j => H (.inr i) (.inr j), ?_⟩
  intro i j
  obtain ⟨i,rfl⟩ := ((order c).trans (coordEquiv m)).surjective i
  obtain ⟨j,rfl⟩ := ((order c).trans (coordEquiv m)).surjective j
  rw [Equiv.trans_apply, Equiv.trans_apply, coordEquiv_apply, coordEquiv_apply, H]
  cases i <;> cases j <;> try exact fun h => (h rfl).elim
  exact fun _ => ⟨_,_,rfl,rfl⟩

private theorem unique_middle {l l' : ℕ} (e : l = l') {h : evenSO (m-l) s F}
    {X Y : Matrix (J (m+1)) (J (m+1)) F} (hx : InMiddle m l h X)
    (hy : InMiddle m l' (cast (congrArg (fun j => ↥(evenSO (m-j) s F)) e) h) Y) :
    X = Y := by
  subst l'
  ext i j
  by_cases hz : X i j = 0 ∧ Y i j = 0
  · exact hz.1.trans hz.2.symm
  have ht : ∃ u v, i = place m l u ∧ j = place m l v := by
    by_cases hi : X i j = 0
    · exact hy.2 i j (fun hj => hz ⟨hi,hj⟩)
    · exact hx.2 i j hi
  obtain ⟨u,v,rfl,rfl⟩ := ht
  exact (hx.1 _ _).trans (hy.1 _ _).symm

private theorem middle_comm {l : ℕ} (hl : l ≤ m) {a : Signed (m+1)}
    (ha : ∀ x : Fin (m+1), l ≤ x.val → a.perm x = x ∧ a.flip x = false)
    {h : evenSO (m-l) s F} {X : Matrix (J (m+1)) (J (m+1)) F}
    (hx : InMiddle m l h X) : (N F a).val * X = X * (N F a).val := by
  ext i j
  obtain ⟨i,rfl⟩ := (Q a).surjective i
  simp only [Matrix.mul_apply, N_apply, ite_mul, mul_ite, zero_mul, mul_zero,
    (Q a).injective.eq_iff, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hp := place_fixed (K := F) hl ha
  by_cases hz : X i j = 0
  · have hz' : X (Q a i) (Q a j) = 0 := by
      by_contra hn
      obtain ⟨u,v,hu,hv⟩ := hx.2 _ _ hn
      have hi := (Q a).injective (hu.trans (hp u).1.symm)
      have hj := (Q a).injective (hv.trans (hp v).1.symm)
      rw [hi,hj,(hp u).1,(hp v).1,←hi,←hj] at hn
      exact hn hz
    rw [hz, hz', zero_mul, mul_zero]
  obtain ⟨u,v,rfl,rfl⟩ := hx.2 _ _ hz
  rw [(hp u).1, (hp v).1, (hp u).2, (hp v).2, mul_comm]

variable [IsModuleTopology ℝ (evenMat m F)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m F)).IsPositive)
  (hr : s = false → ∀ x : F, star x = x)
  {B : BlockMap c.widen d.widen} {a : Signed (m+1)} {z : ZMod 2}

private theorem intertwine (ha : BC.Corresponds B a) (x : c.widen.Blocks F)
    (r : evenSO (m-c.last) s F) :
    N F a * (evenLeviEquiv c s hp hr (x,r)).val.val * (N F a)⁻¹ =
      (evenLeviEquiv d s hp hr (act B x,
        cast (congrArg (fun j => ↥(evenSO (m-j) s F)) ha.1) r)).val.val := by
  let y := act B x
  let r' := cast (congrArg (fun j => ↥(evenSO (m-j) s F)) ha.1) r
  have hx := inMiddle (c := c) x r
  have hy := inMiddle (c := d) y r'
  have hh := middle_comm (last_le c) ha.2.2 hx
  have heq := unique_middle ha.1 hx hy
  have hm := congrArg Units.val (gl_intertwine hp ha x)
  change (N F a).val * (glPart c.widen x).val =
    (glPart d.widen y).val * (N F a).val at hm
  conv_rhs at hh => rw [heq]
  rw [Matrix.mul_sub, Matrix.sub_mul, hm, sub_left_inj] at hh
  rw [mul_inv_eq_iff_eq_mul]
  exact Units.ext hh

/-- Matrix with a separate factor for the last sign change in the original real or complex basis. -/
def representative (F : Type) [RCLike F] (s : Bool) (z : ZMod 2) (a : Signed (m+1)) : G (m+1) F :=
  (if z = 0 then 1 else reflection m s F) * N F (changeLast z a)

/-- The pullback of the residual group, including the possible outer automorphism. -/
def residual (F : Type) [RCLike F] (s : Bool) (z : ZMod 2) {l r : ℕ} (h : l = r) :
    evenSO r s F →ₜ* evenSO l s F :=
  (rankPullback (fun i => evenSO i s F) h).comp
    (if z = 0 then ContinuousMonoidHom.id _ else
      ⟨(epsilonTwist r s F).toMonoidHom, continuous_epsilonTwist r s F⟩)

theorem conjugates (ha : Corresponds B z a) (x : c.widen.Blocks F) (r : evenSO (m-d.last) s F) :
    (representative F s z a)⁻¹ * (evenLeviEquiv d s hp hr (act B x,r)).val.val *
        representative F s z a =
      (evenLeviEquiv c s hp hr (x, residual F s z (congrArg (m - ·) ha.1) r)).val.val := by
  let h : c.last = d.last := ha.1
  let R := fun i => ↥(evenSO i s F)
  have he (u : evenSO (m-d.last) s F) :=
    intertwine hp hr (c := c) (d := d) (bc_of_corresponds ha) x
      (rankPullback R (congrArg (m - ·) h) u)
  have hconj (u : evenSO (m-d.last) s F) :
      (N F (changeLast z a))⁻¹ * (evenLeviEquiv d s hp hr (act B x,u)).val.val *
          N F (changeLast z a) =
        (evenLeviEquiv c s hp hr (x, rankPullback R (congrArg (m - ·) h) u)).val.val := by
    have hu := (he u).trans (congrArg
      (fun v : evenSO (m-d.last) s F => (evenLeviEquiv d s hp hr (act B x,v)).val.val)
      (PinnedBlocks.cast_rankPullback R h m u))
    rw [← hu, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]
  unfold representative residual
  by_cases hz : z = 0
  · rw [ite_eq_left hz, ite_eq_left hz, one_mul]
    exact hconj r
  rw [ite_eq_right hz, ite_eq_right hz, mul_inv_rev, ← mul_assoc _ _ (N F (changeLast z a)),
    mul_assoc (N F (changeLast z a))⁻¹, mul_assoc (N F (changeLast z a))⁻¹ _ (reflection m s F)]
  have href : (reflection m s F)⁻¹ * (evenLeviEquiv d s hp hr (act B x,r)).val.val *
      reflection m s F =
      (evenLeviEquiv d s hp hr (act B x,epsilonTwist _ s F r)).val.val := by
    have H := reflection_conj_leviHom d s (act B x) r.val
    rw [reflection_inv] at H ⊢
    exact H
  rw [href]
  exact hconj _

end Langlands.Endoscopy.ClassicalTits.Even.ArchChart

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open ClassicalTits Langlands.Shimura
open ClassicalTits.Even.ArchChart
open EvenOrthogonal (Cuts)

/-- Restrict a matrix conjugation to two subgroups once its effect on the charts is known. -/
theorem PinnedBlocks.exists_conjugation {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} {P Q : Subgroup H}
    {J L : Type} [Group J] [TopologicalSpace J] [Group L] [TopologicalSpace L]
    {F : Type} [RCLike F] {n : ℕ} {c d : Cuts n} (B : BlockMap c d)
    (e : (c.Blocks F × J) ≃ₜ* P) (f : (d.Blocks F × L) ≃ₜ* Q)
    (β : L →ₜ* J) (g : G)
    (hg : ∀ x r, g⁻¹ * (f (B.act (1 : F ≃ₐ[F] F) (one_mul 1) x,r)).val.val * g =
      (e (x,β r)).val.val) :
    ∃ γ : Q →ₜ* P, (∀ q, (γ q).val.val = g⁻¹ * q.val.val * g) ∧
      PullsBack B e f (1 : F ≃ₐ[F] F) (one_mul 1) β γ := by
  have hh (q : Q) : ∃ p : P, p.val.val = g⁻¹ * q.val.val * g := by
    obtain ⟨⟨y,r⟩, rfl⟩ := f.surjective q
    obtain ⟨x,rfl⟩ := act_surjective B (1 : F ≃ₐ[F] F) (one_mul 1) y
    exact ⟨_, (hg x r).symm⟩
  choose t ht using hh
  let γ : Q →ₜ* P := {
    toFun := t
    map_one' := Subtype.ext (Subtype.ext (by
      change (t 1).val.val = (1 : G)
      rw [ht]
      change g⁻¹ * (1 : G) * g = 1
      rw [mul_one, inv_mul_cancel]))
    map_mul' := fun x y => Subtype.ext (Subtype.ext (by
      change (t (x*y)).val.val = (t x).val.val * (t y).val.val
      rw [ht, ht, ht]
      change g⁻¹ * (x.val.val * y.val.val) * g = _
      group))
    continuous_toFun := by
      apply continuous_induced_rng.mpr
      apply continuous_induced_rng.mpr
      change Continuous (fun q => (t q).val.val)
      simp_rw [ht]
      exact (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
        continuous_const }
  refine ⟨γ, ht, fun x r => Subtype.ext (Subtype.ext ?_)⟩
  exact (ht _).trans (hg x r)

variable {m : ℕ} {s : Bool} {c d : Cuts m} {F : Type} [RCLike F]
  [IsModuleTopology ℝ (evenMat m F)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m F)).IsPositive)
  (hr : s = false → ∀ x : F, star x = x)
  {B : BlockMap c.widen d.widen} {a : Signed (m+1)} {z : ZMod 2}

/-- The connected pullback for a signed permutation preserving the residual axes as a set. -/
theorem evenTits_pullsBack (ha : Even.Corresponds B z a) :
    ∃ γ : (specialFlag m s F hp (SplitBC.cutLabel .sp d.widen) (evenPerm_widen m s d)).pair.leviSubgroup
        →ₜ* (specialFlag m s F hp (SplitBC.cutLabel .sp c.widen) (evenPerm_widen m s c)).pair.leviSubgroup,
      (∀ q, (γ q).val.val = (representative F s z a)⁻¹ * q.val.val * representative F s z a) ∧
      PinnedBlocks.PullsBack B (evenLeviEquiv c s hp hr) (evenLeviEquiv d s hp hr)
        (1 : F ≃ₐ[F] F) (one_mul 1) (residual F s z (congrArg (m - ·) ha.1)) γ :=
  PinnedBlocks.exists_conjugation B _ _ _ _ (conjugates hp hr (c := c) (d := d) ha)

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
