import Langlands.Endoscopy.Weighted.FacetRadicalIntegral
import Langlands.Endoscopy.Weighted.FacetRadicalProof
import Langlands.Endoscopy.Weighted.FacetLatticeTopologyProof
import Langlands.Endoscopy.Weighted.RadicalGradeProof
import Langlands.Endoscopy.Weighted.FacetFixed
import Langlands.Endoscopy.Weighted.UnipotentHaarProof

/-! # Integration of inflated tests in facet coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie Classical

attribute [local instance] lieSpaceTop lieSpaceMeasurable

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

private theorem grid_next {e : ℕ} (he : 0 < e) {a : ℚ} (ha : OnGrid e a)
    {q : WithTop ℚ} (hq : ∀ t : ℚ, q = t → OnGrid e t) :
    (a : WithTop ℚ) < q ↔ ↑(a + 1 / (e : ℚ)) ≤ q := by
  have he' : (0 : ℚ) < e := by exact_mod_cast he
  induction q using WithTop.recTopCoe with
  | top => simp
  | coe b =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hq b rfl
    rw [WithTop.coe_lt_coe, WithTop.coe_le_coe, ← mul_lt_mul_iff_left₀ he',
      ← mul_le_mul_iff_left₀ he', add_mul, div_mul_cancel₀ _ he'.ne', hm, hn]
    exact_mod_cast (Int.add_one_le_iff (a := m) (b := n)).symm

private theorem grid_length {d : ℚ} {e : ℕ} (he : 0 < e) (hd : OnGrid e d) :
    ((d * e).num.natAbs : ℚ) / e = |d| := by
  obtain ⟨m, hm⟩ := hd
  have he' : (0 : ℚ) < e := by exact_mod_cast he
  rw [div_eq_iff he'.ne', show |d| * (e : ℚ) = |d * e| by rw [abs_mul, abs_of_pos he'],
    hm, Rat.num_intCast, Nat.cast_natAbs, Int.cast_abs]

universe a

/-- Read the two ends of the filtration in the order dictated by the sign of `d`. -/
private theorem grid_volume (hg : RadicalGradeStatement.{u,u,u,a,a,a})
    {U : Type u} [AddCommGroup U] [TopologicalSpace U] [IsTopologicalAddGroup U]
    [T2Space U] [MeasurableSpace U] [BorelSpace U] (dN : Measure U) [dN.IsAddHaarMeasure]
    {d : ℚ} {e : ℕ} (he : 0 < e) (hd : OnGrid e d)
    (M : ℚ → AddSubgroup U) (Z : ℚ → Type a) [∀ q, AddCommGroup (Z q)] [∀ q, Finite (Z q)]
    (p : ∀ q, M q →+ Z q) (hs : ∀ q, Function.Surjective (p q))
    (ht : ∀ q, IsOpen (M q : Set U) ∧ IsCompact (M q : Set U))
    (hle : ∀ q, OnGrid e q → M (q + 1 / e) ≤ M q)
    (hk : ∀ q, OnGrid e q → ∀ n : M q, p q n = 0 ↔ n.val ∈ M (q + 1 / e))
    (hdN : dN (M 0 : Set U) = 1) :
    dN.real (M d : Set U) =
      let c := ∏ i ∈ Finset.range (d * e).num.natAbs,
        (Nat.card (Z (min d 0 + (i : ℚ) / e)) : ℝ)
      if d ≤ 0 then c else c⁻¹ := by
  let k := (d * e).num.natAbs
  let q (i : ℕ) := min d 0 + (i : ℚ) / e
  have he' : (0 : ℚ) < e := by exact_mod_cast he
  have hq (i : ℕ) : OnGrid e (q i) := by
    have hmin : OnGrid e (min d 0) := by
      rcases le_total d 0 with h|h
      · rwa [min_eq_left h]
      · rw [min_eq_right h]
        exact ⟨0, by simp⟩
    exact hmin.add ⟨i, by rw [div_mul_cancel₀ _ he'.ne', Int.cast_natCast]⟩
  have hstep (i : ℕ) : q (i + 1) = q i + 1 / e := by
    simp only [q, Nat.cast_add, Nat.cast_one, add_div, add_assoc]
  let : ∀ q, Fintype (Z q) := fun _ => Fintype.ofFinite _
  let vol (t : ℚ) := dN.real (M t : Set U)
  have hzero : vol 0 = 1 := by simp only [vol, measureReal_def, hdN, ENNReal.toReal_one]
  have hrat :
      vol (q 0) / vol (q k) = ∏ i : Fin k, (Fintype.card (Z (q i.val)) : ℝ) ∧
      vol (q k) / vol (q 0) = (∏ i : Fin k, (Fintype.card (Z (q i.val)) : ℝ))⁻¹ := by
    refine (hg dN).2 k (fun i => M (q i)) (fun i _ => ht (q i)) (fun i => Z (q i.val))
      (fun i => p (q i.val)) (fun i => hs (q i.val)) ?_ ?_
    · intro i
      rw [hstep]
      exact hle _ (hq _)
    · intro i n
      rw [hstep]
      exact hk _ (hq _) n
  simp only [← Nat.card_eq_fintype_card,
    Fin.prod_univ_eq_prod_range (fun i => (Nat.card (Z (q i)) : ℝ)) k] at hrat
  have h0 : q 0 = min d 0 := by simp [q]
  have hend : q k = min d 0 + |d| := by unfold q k; rw [grid_length he hd]
  dsimp only
  by_cases h : d ≤ 0
  · rw [ite_eq_left h]
    rw [h0, hend, min_eq_left h, abs_of_nonpos h, add_neg_cancel, hzero, div_one] at hrat
    exact hrat.1
  · rw [ite_eq_right h]
    have hh := le_of_not_ge h
    rw [h0, hend, min_eq_right hh, abs_of_nonneg hh, zero_add, hzero, div_one] at hrat
    exact hrat.2

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k]
variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {L : Chart S P}

/-- There is no cancellation between smaller roots and positive roots. -/
private theorem split_mem (f : C.Coordinates) (b : L.Coordinates)
    (j : L.G ⟶ C.G) (h : S ⊆ R) (hr : f.Restricts b h j)
    (w : D.X →ₗ[ℤ] ℤ) (hw : ∀ a : S, w (D.datum.root a) = 0)
    (v : ToralPoint D ℚ) (d : ℚ) (Y : RationalLie.Space L.G) (X : RationalLie.Space C.G)
    (hX : (f.coords X).1 = 0 ∧ ∀ a : R, w (D.datum.root a) ≤ 0 → (f.coords X).2 a = 0) :
    Lie.targetMapLinear j F Y + X ∈ f.lattice v d ↔
      Y ∈ b.lattice v d ∧ X ∈ f.lattice v d := by
  refine ⟨fun hsum => ?_, fun hy => (f.lattice v d).add_mem
    ((hr.lattice v d Y).mpr hy.1) hy.2⟩
  have hx : X ∈ f.lattice v d := by
    apply (f.mem_lattice v d X).mpr
    refine ⟨by simp [hX.1], fun a => ?_⟩
    by_cases ha : a.val ∈ S
    · simp [hX.2 a (hw ⟨a.val, ha⟩).le]
    · have ht := ((f.mem_lattice v d _).mp hsum).2 a
      simpa only [map_add, hr.coords, Prod.snd_add, Pi.add_apply, insertRoots, dite_eq_right ha,
        zero_add] using ht
  refine ⟨(hr.lattice v d Y).mp ?_, hx⟩
  simpa only [add_sub_cancel_right] using (f.lattice v d).sub_mem hsum hx

/-- On the radical only the root coordinates enter the transition to the next depth. -/
private theorem strict_next (f : C.Coordinates) (v : ToralPoint D ℚ) {e : ℕ} (he : 0 < e)
    (hv : ∀ a : R, OnGrid e (v (D.datum.root a)))
    (hval : ∀ X a (q : ℚ), P.graded.val ((f.coords X).2 a) = q → OnGrid e q)
    (q : ℚ) (hq : OnGrid e q) (X : RationalLie.Space C.G) (hz : (f.coords X).1 = 0) :
    X ∈ f.strict v q ↔ X ∈ f.lattice v (q + 1 / e) := by
  rw [f.mem_strict, f.mem_lattice]
  refine and_congr (by simp [hz]) (forall_congr' fun a => ?_)
  rw [show rootDepth v (q + 1 / e) a = rootDepth v q a + 1 / e by unfold rootDepth; ring]
  exact grid_next he (hq.sub (hv a)) (hval X a)

/-- Lift a smaller grade element and take the leading term of its inclusion. -/
private theorem extend_grade (f : C.Coordinates) (b : L.Coordinates)
    (j : L.G ⟶ C.G) (h : S ⊆ R) (hr : f.Restricts b h j)
    (v : ToralPoint D ℚ) (d : ℚ) (t : Transport R k) (s : Transport S k)
    (ht : (f.leading v d).range = t.grade v d) (hs : (b.leading v d).range = s.grade v d) :
    ∃ I : s.grade v d →+ t.grade v d, ∀ z, (I z).val = (z.val.1, insertRoots h z.val.2) := by
  have hm (z : s.grade v d) : (z.val.1, insertRoots h z.val.2) ∈ t.grade v d := by
    obtain ⟨Y, hY⟩ := hs.ge z.property
    exact ht.le ⟨_, (hr.leading v d Y).trans (congrArg
      (fun x : Residues S k => (x.1, insertRoots h x.2)) hY)⟩
  refine ⟨{ toFun := fun z => ⟨_, hm z⟩
            map_zero' := ?_
            map_add' := ?_ }, fun _ => rfl⟩
  · apply Subtype.ext
    refine Prod.ext rfl (funext fun a => ?_)
    change insertRoots h (0 : S → AlgebraicClosure k) a = 0
    simp [insertRoots]
  · intro z z'
    apply Subtype.ext
    refine Prod.ext rfl (funext fun a => ?_)
    change insertRoots h (z.val.2 + z'.val.2) a = insertRoots h z.val.2 a + insertRoots h z'.val.2 a
    by_cases ha : a.val ∈ S <;> simp [insertRoots, ha]

/-- Restrict the leading map to the radical. Its fibres pull back from the ambient space. -/
private theorem restrict_reduction (htop : LatticeTopologyStatement.{i,x,y,r,u})
    (f : C.Coordinates) (U : Submodule F (RationalLie.Space C.G))
    (w : D.X →ₗ[ℤ] ℤ) (v : ToralPoint D ℚ) (t : Transport R k) (q : ℚ)
    (ht : (f.leading v q).range = t.grade v q)
    (him : f.reduce v q t ht.le '' {X : f.lattice v q | X.val ∈ U} =
      (t.radical w v q : Set (t.grade v q))) :
    let M := (f.lattice v q).comap U.subtype.toAddMonoidHom
    ∃ p : M →+ t.radical w v q, Function.Surjective p ∧
      (∀ n : M, (p n).val = f.reduce v q t ht.le ⟨n.val.val, n.property⟩) ∧
      ∀ z, let fibre := {n : U | ∃ hn : n ∈ M, p ⟨n, hn⟩ = z}
           IsOpen fibre ∧ IsCompact fibre := by
  let M := (f.lattice v q).comap U.subtype.toAddMonoidHom
  let inc : M →+ f.lattice v q :=
    { toFun := fun n => ⟨n.val.val, n.property⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let r : M →+ t.grade v q := (f.reduce v q t ht.le).comp inc
  have hr (n : M) : r n ∈ t.radical w v q := by
    rw [← SetLike.mem_coe, ← him]
    exact ⟨inc n, n.val.property, rfl⟩
  let p : M →+ t.radical w v q :=
    { toFun := fun n => ⟨r n, hr n⟩
      map_zero' := Subtype.ext r.map_zero'
      map_add' := fun x y => Subtype.ext (r.map_add' x y) }
  refine ⟨p, ?_, fun _ => rfl, ?_⟩
  · intro z
    obtain ⟨X, hX, h⟩ := (Set.ext_iff.mp him z.val).mpr z.property
    exact ⟨⟨⟨X.val, hX⟩, X.property⟩, Subtype.ext h⟩
  · intro z
    have : IsModuleTopology F (RationalLie.Space C.G) := ⟨rfl⟩
    have hc := (UnipotentHaar.isClosed_submodule U).isClosedEmbedding_subtypeVal
    have hf := (htop f v q).2.2.2.2 z.val.val
    have heq : {n : U | ∃ hn : n ∈ M, p ⟨n, hn⟩ = z} =
        Subtype.val ⁻¹' {X : RationalLie.Space C.G | ∃ hx : X ∈ f.lattice v q,
          f.leading v q ⟨X, hx⟩ = z.val.val} := by
      ext n
      exact exists_congr fun _ => Subtype.ext_iff.trans Subtype.ext_iff
    dsimp only
    rw [heq]
    exact ⟨hf.1.preimage hc.continuous, hc.isCompact_preimage hf.2⟩

omit [Finite k] in
private theorem average_eq (t : Transport R k) (s : Transport S k) (h : S ⊆ R)
    (w : D.X →ₗ[ℤ] ℤ) (v : ToralPoint D ℚ) (d : ℚ) [Finite (t.grade v d)]
    (I : s.grade v d →+ t.grade v d) (hI : ∀ z, (I z).val = (z.val.1, insertRoots h z.val.2))
    (φ : t.grade v d → ℂ) :
    let _ := Fintype.ofFinite (t.radical w v d)
    t.radicalAverage s h w v d φ = fun z => (Fintype.card (t.radical w v d) : ℂ)⁻¹ *
      ∑ n : t.radical w v d, φ (I z + n.val) := by
  funext z
  have hm := (I z).property
  rw [hI] at hm
  dsimp only [Transport.radicalAverage]
  rw [dite_eq_left hm, show (⟨_, hm⟩ : t.grade v d) = I z from Subtype.ext (hI z).symm]

private theorem radicalIntegral_of_inputs
    (hsupp : RadicalSupportStatement.{i,x,y,r,u}) (htop : LatticeTopologyStatement.{i,x,y,r,u})
    (hg : RadicalGradeStatement.{u,u,u,max i r x,max i r x,max i r x}) :
    RadicalIntegralStatement.{i,x,y,r,u} := by
  intro D R S k _ _ F _ _ _ _ A B P C L f b j h hr ν _ w ha hw v d e he hd hv hval
    t s _ _ ht hs dN _ hN
  have : IsModuleTopology F (RationalLie.Space C.G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (RationalLie.Space C.G) := IsModuleTopology.isTopologicalAddGroup F _
  have : T1Space (RationalLie.Space C.G) := IsTopologicalAddGroup.t1Space _
    (UnipotentHaar.isClosed_submodule (⊥ : Submodule F (RationalLie.Space C.G)))
  have : BorelSpace (RationalLie.Space C.G) := ⟨rfl⟩
  let U := C.radicalLie ν
  let N := U.subtype.toAddMonoidHom
  let M (q : ℚ) := (f.lattice v q).comap N
  obtain ⟨hsup, _, him⟩ := hsupp f ν w ha
  have hpos (n : U) := (hsup n.val).mp n.property
  choose p hp hred hfib using fun q =>
    restrict_reduction htop f U w v t q (ht q) (him t v q (ht q))
  have hvol : dN.real (M d : Set U) = t.radicalRatio w v d e := by
    refine grid_volume hg dN he hd M (fun q => ↥(t.radical w v q)) p hp ?_ ?_ ?_ hN
    · intro q
      have hc := (UnipotentHaar.isClosed_submodule U).isClosedEmbedding_subtypeVal
      have htq := htop f v q
      exact ⟨htq.1.preimage hc.continuous, hc.isCompact_preimage htq.2.1⟩
    · intro q hq n hn
      exact f.strict_le v q ((strict_next f v he hv hval q hq n.val (hpos n).1).mpr hn)
    · intro q hq n
      rw [Subtype.ext_iff, hred q n]
      exact (f.reduce_zero_iff v q t (ht q).le _).trans
        (strict_next f v he hv hval q hq n.val.val (hpos n.val).1)
  have split (Y : RationalLie.Space L.G) (n : U) :=
    split_mem f b j h hr w hw v d Y n.val (hpos n)
  refine ⟨hvol, split, ?_⟩
  obtain ⟨I, hI⟩ := extend_grade f b j h hr v d t s (ht d) hs
  let J := (Lie.targetMapLinear j F).toAddMonoidHom
  let : Fintype (t.radical w v d) := Fintype.ofFinite _
  have hadd (Y : b.lattice v d) (n : M d) (hmem : J Y.val + N n.val ∈ f.lattice v d) :
      f.reduce v d t (ht d).le ⟨J Y.val + N n.val, hmem⟩ =
        I (b.reduce v d s hs.le Y) + (p d n).val := by
    let Y' : f.lattice v d := ⟨J Y.val, (hr.lattice v d Y.val).mpr Y.property⟩
    let n' : f.lattice v d := ⟨N n.val, n.property⟩
    change f.reduce v d t (ht d).le (Y' + n') = _
    rw [map_add, hred d n]
    exact congrArg (· + f.reduce v d t (ht d).le n')
      (Subtype.ext ((hr.leading v d Y).trans (hI (b.reduce v d s hs.le Y)).symm))
  intro φ Y
  dsimp only
  rw [← hvol, average_eq t s h w v d I hI φ]
  exact (hg dN).1 J N (f.lattice v d) (b.lattice v d) (M d) split I
    (t.radical w v d).subtype (f.reduce v d t (ht d).le) (b.reduce v d s hs.le)
    (p d) (hp d) (hfib d) hadd φ Y

theorem radicalIntegral : RadicalIntegralStatement.{i,x,y,r,u} :=
  radicalIntegral_of_inputs radicalSupport latticeTopology radicalGrade

end Langlands.Endoscopy.Weighted.Facet
