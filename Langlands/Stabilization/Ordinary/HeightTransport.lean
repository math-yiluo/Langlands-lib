import Langlands.Stabilization.Ordinary.HeightSlice

/-! # Transporting ordinary stable transversals along a regular torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
open CategoryTheory AlgebraicGeometry Filter Topology
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology GaloisPointComparison
open Langlands.TraceFormula.Ordinary.RationalTest
open scoped Classical CategoryTheory.MonObj PointInstances

namespace Langlands.Stabilization.Ordinary.HeightRows.Slice

open StableRepresentatives
attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff

section Group
variable {G : Type*} [Group G] {H : Type*} [Group H]

def act (x p : G) := x⁻¹ * p * x

theorem act_mul (x y p : G) : act (x * y) p = act y (act x p) := by
  simp [act, mul_assoc]

theorem act_map (f : G →* H) (x p : G) : f (act x p) = act (f x) (f p) := by
  simp [act]

theorem act_eq (x y p : G) : act x p = act y p ↔ Commute (x * y⁻¹) p := by
  change _ ↔ x * y⁻¹ * p = p * (x * y⁻¹)
  constructor
  · intro h
    simpa [act, mul_assoc] using congrArg (fun z => x * z * y⁻¹) h.symm
  · intro h
    simpa [act, mul_assoc] using congrArg (fun z => x⁻¹ * z * y) h.symm

theorem act_fixed (x p : G) : act x p = p ↔ Commute x p := by
  simpa only [show act (1 : G) p = p by simp [act], inv_one, mul_one] using act_eq x 1 p
end Group

variable {F : Type} [Field F] [NumberField F] {v : Place F}
  {A : LocalTestData v} {i : A.I}
local notation "k" => AtPlace F v
local notation "L" => AlgebraicClosure k
local notation "Gr" => Component.G (A.C i)
local notation "GK" => baseChanged k L Gr
local notation "up" => rationalExtend k L Gr
local notation "gal" => rationalConjugate k L Gr

theorem mem_stab (p : A.Reg i) (x : (A.C i).points) :
    x ∈ A.stabilizer i p ↔ Commute x p.val := act_fixed x p.val

theorem commute_of_stab {p q : A.Reg i} (h : A.stabilizer i q = A.stabilizer i p) :
    Commute q.val p.val := by
  rw [← mem_stab, ← h, mem_stab]

theorem stab_of_commute {p q : A.Reg i} (h : Commute q.val p.val) :
    A.stabilizer i q = A.stabilizer i p := by
  have : IsAffineHom (Gr).X.hom := (A.C i).reductive.isAffineHom
  have aux {a b : A.Reg i} (hab : Commute b.val a.val) {z : (A.C i).points}
      (hz : Commute z a.val) : Commute z b.val := by
    change z * b.val = b.val * z
    apply ext_injective (J := Gr)
    rw [map_mul, map_mul]
    exact (geometric_commute a.property hab (hz.map up)).eq
  ext z
  rw [mem_stab, mem_stab]
  exact ⟨aux h.symm, aux h⟩

theorem geometric_iff (p q : (A.C i).points) :
    geometricConjugate (Iso.refl Gr) p q ↔ ∃ x, act x (up p) = up q := by
  rw [geometricConjugate_iff]
  simp only [twistK_conj, Iso.refl_hom, CategoryTheory.Functor.map_id, Grp.id_hom_hom,
    Category.comp_id, act]

theorem equations {p q : A.Reg i} (h : Commute q.val p.val) (x y : rationalPoints GK) :
    act x (up p.val) = act y (up p.val) ↔ act x (up q.val) = act y (up q.val) := by
  rw [act_eq, act_eq]
  exact ⟨fun hz => geometric_commute p.property h hz,
    fun hz => geometric_commute q.property h.symm hz⟩

theorem regular_conjugate (p : A.Reg i) (R : A.Representatives i p)
    {y : (A.C i).points} (h : geometricConjugate (Iso.refl Gr) p.val y) :
    (A.C i).StronglyRegular y := by
  obtain ⟨r, _, b, hb⟩ := R.covers y h
  have hy := r.property.1.of_isConj (y := y) (isConj_iff.mpr ⟨b⁻¹, by rwa [inv_inv]⟩)
  have ht := Local.geometricRegularTransport k (A.C i) (A.C i) (𝟙 Gr) p.val y p.property.1 hy h
  simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] at ht
  exact ht.mp p.property

/-- A single geometric conjugator descends on the whole regular slice. -/
theorem transport {p q r : A.Reg i} (T : A.Representatives i q) (h : Commute q.val p.val)
    {x : rationalPoints GK} (hx : act x (up p.val) = up r.val) :
    ∃ u : A.Reg i, act x (up q.val) = up u.val ∧ Commute u.val r.val := by
  have : IsAffineHom (Gr).X.hom := (A.C i).reductive.isAffineHom
  have fix : ∀ σ, gal σ (act x (up q.val)) = act x (up q.val) := by
    intro σ
    have a (y : (A.C i).points) : gal σ (act x (up y)) = act (gal σ x) (up y) := by
      simp only [act, map_mul, map_inv, rationalConjugate_rationalExtend]
    rw [a, ← equations h, ← a, hx, rationalConjugate_rationalExtend]
  obtain ⟨y, hy⟩ := TorusTransporter.exists_rationalExtend_of_fixed k L (G := Gr) _ fix
  have reg := regular_conjugate q T ((geometric_iff _ _).mpr ⟨x, hy.symm⟩)
  refine ⟨⟨y, reg⟩, hy.symm, ?_⟩
  change y * r.val = r.val * y
  apply ext_injective (J := Gr)
  rw [map_mul, map_mul, hy, ← hx]
  simpa only [act, inv_inv] using ((h.map up).conj x⁻¹).eq

theorem tendsto_transport {p r : A.Reg i} {q u : ℕ → A.Reg i}
    {x : rationalPoints GK} (hx : act x (up p.val) = up r.val)
    (h : ∀ n, act x (up (q n).val) = up (u n).val)
    (ht : Tendsto (fun n => (q n).val) atTop (𝓝 p.val)) :
    Tendsto (fun n => (u n).val) atTop (𝓝 r.val) := by
  obtain ⟨τ, hring, hinv, ht₂, hclosed⟩ := closureTopology v
  have : IsAffine (GK).X.left := by
    change IsAffine (CategoryTheory.Limits.pullback (Gr).X.hom (baseMap k L))
    infer_instance
  have : LocallyOfFiniteType (GK).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd (Gr).X.hom (baseMap k L))
    infer_instance
  let : TopologicalSpace (rationalPoints GK) := rationalPointTopology L (GK).X
  have := rationalPoint_isTopologicalGroup L GK
  have he := RegularSlice.closed_extend (J := Gr) hclosed
  have hc : Continuous (fun y => act x (up y)) :=
    (continuous_const.mul he.continuous).mul continuous_const
  rw [he.tendsto_nhds_iff, ← hx]
  exact ((hc.tendsto _).comp ht).congr h

abbrev Rep (b : A.StableInputs) (p : A.Reg i) := ↥(b.R i p).reps

theorem match_reps (b : A.StableInputs) (p : A.Reg i) (q : ℕ → A.Reg i)
    (ht : Tendsto (fun n => (q n).val) atTop (𝓝 p.val))
    (hc : ∀ n, A.stabilizer i (q n) = A.stabilizer i p) :
    ∃ e : ∀ n, Rep b p ≃ Rep b (q n), ∀ r : Rep b p,
      ∃ u : ℕ → A.Reg i, Tendsto (fun n => (u n).val) atTop (𝓝 r.val.val) ∧
        ∀ n, A.stabilizer i (u n) = A.stabilizer i r.val ∧
          ∃ g : (A.C i).points, act g (u n).val = (e n r).val.val := by
  have : IsAffineHom (Gr).X.hom := (A.C i).reductive.isAffineHom
  have h (n) := commute_of_stab (hc n)
  choose x hx using fun r : Rep b p =>
    (geometric_iff _ _).mp ((b.R i p).stable r.val r.property)
  choose u hu hcomm using fun (r : Rep b p) (n : ℕ) =>
    transport (b.R i (q n)) (h n) (hx r)
  choose t ht' g hg using fun (n : ℕ) (r : Rep b p) =>
    (b.R i (q n)).covers (u r n).val ((geometric_iff _ _).mpr ⟨x r, hu r n⟩)
  let e (n : ℕ) (r : Rep b p) : Rep b (q n) := ⟨t n r, ht' n r⟩
  have he (n) (r : Rep b p) : act (g n r) (e n r).val.val = (u r n).val := hg n r
  have bij (n : ℕ) : Function.Bijective (e n) := by
    constructor
    · intro r s eq
      let a := (g n r)⁻¹ * g n s
      apply Subtype.ext
      apply (b.R i p).unique _ r.property _ s.property a
      change act a r.val.val = s.val.val
      apply ext_injective (J := Gr)
      rw [act_map, ← hx, ← hx s, ← act_mul, equations (h n), act_mul, hu, hu s,
        ← he, ← he n s, ← act_map, ← act_mul, show g n r * a = g n s by simp [a], eq]
    · intro s
      obtain ⟨y, hy⟩ := (geometric_iff _ _).mp ((b.R i (q n)).stable s.val s.property)
      obtain ⟨w, hw, _⟩ := transport (b.R i p) (h n).symm hy
      obtain ⟨r, hr, a, ha⟩ := (b.R i p).covers w.val ((geometric_iff _ _).mpr ⟨y, hw⟩)
      let r' : Rep b p := ⟨r, hr⟩
      refine ⟨r', Subtype.ext ((b.R i (q n)).unique _ (e n r').property _ s.property (g n r' * a) ?_)⟩
      change act (g n r' * a) (e n r').val.val = s.val.val
      change act a r'.val.val = w.val at ha
      apply ext_injective (J := Gr)
      rw [act_mul, he, act_map, ← hu, ← hy, ← act_mul, ← equations (h n), act_mul, hx,
        ← act_map, ha, hw]
  refine ⟨fun n => Equiv.ofBijective (e n) (bij n), fun r =>
    ⟨u r, tendsto_transport (hx r) (hu r) ht, fun n =>
      ⟨stab_of_commute (hcomm r n), (g n r)⁻¹, ?_⟩⟩⟩
  change act _ _ = (e n r).val.val
  rw [← he, ← act_mul, mul_inv_cancel]
  simp [act]

end Langlands.Stabilization.Ordinary.HeightRows.Slice
