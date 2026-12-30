import Langlands.Stabilization.Ordinary.CoverageCoordinates

/-! # Interpolation of the finite variables of a projected test -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.TraceFormula.Ordinary CentralFibre Langlands.Stabilization.Ordinary.Spectral

namespace Langlands.Stabilization.Ordinary.RealizedLevels.Coverage

/-- A family of functions with common compact support modulo the centre,
common character and common open right stabilizer can be interpolated inside
any submodule containing the family. The coefficients are values of the
original functions at a fixed finite set. -/
private theorem interpolate {P X T : Type} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] (U : Subgroup P) (ho : IsOpen (U : Set P))
    (C : Set P) (hc : IsCompact C) (e : T → P) (χ : T → ℂˣ)
    (E : Submodule ℂ (P → ℂ)) (f : X → P → ℂ) (hf : ∀ x, f x ∈ E)
    (hr : ∀ x y, ∀ k ∈ U, f x (y * k) = f x y)
    (hz : ∀ x t y, f x (e t * y) = (χ t : ℂ) * f x y)
    (hs : ∀ x y, f x y ≠ 0 → ∃ t, e t * y ∈ C) :
    ∃ (J : Type) (_ : Fintype J) (a : J → P) (φ : J → E),
      ∀ x y, f x y = ∑ j, f x (a j) * (φ j).val y := by
  let W : Submodule ℂ (P → ℂ) :=
    { carrier := {g | g ∈ E ∧ (∀ y, ∀ k ∈ U, g (y * k) = g y) ∧
        (∀ t y, g (e t * y) = (χ t : ℂ) * g y) ∧ (∀ y, (∀ t, e t * y ∉ C) → g y = 0)}
      zero_mem' := ⟨E.zero_mem, by simp, by simp, by simp⟩
      add_mem' := by
        rintro g h ⟨hg, rg, zg, sg⟩ ⟨hh, rh, zh, sh⟩
        refine ⟨E.add_mem hg hh, fun y k hk => ?_, fun t y => ?_, fun y hy => ?_⟩
        · simp only [Pi.add_apply, rg y k hk, rh y k hk]
        · simp only [Pi.add_apply, zg, zh, mul_add]
        · simp only [Pi.add_apply, sg y hy, sh y hy, zero_add]
      smul_mem' := by
        rintro c g ⟨hg, rg, zg, sg⟩
        refine ⟨E.smul_mem c hg, fun y k hk => ?_, fun t y => ?_, fun y hy => ?_⟩
        · simp only [Pi.smul_apply, rg y k hk]
        · simp only [Pi.smul_apply, zg, smul_eq_mul, mul_left_comm c]
        · simp only [Pi.smul_apply, sg y hy, smul_zero] }
  let : DiscreteTopology (P ⧸ U) := QuotientGroup.discreteTopology ho
  let S := (hc.image (QuotientGroup.continuous_mk (N := U))).finite_of_discrete.toFinset
  let a (j : ↥S) := j.val.out
  let ev : W →ₗ[ℂ] (↥S → ℂ) := LinearMap.pi fun j => (LinearMap.proj (a j)).comp W.subtype
  have hi : LinearMap.ker ev = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    have h0 := LinearMap.mem_ker.mp hg
    obtain ⟨_, rg, zg, sg⟩ := g.property
    apply (Submodule.mem_bot ℂ).mpr
    apply Subtype.ext
    funext y
    by_cases hy : ∃ t, e t * y ∈ C
    · obtain ⟨t, ht⟩ := hy
      let j : ↥S := ⟨QuotientGroup.mk (e t * y), by
        rw [Set.Finite.mem_toFinset]
        exact ⟨_, ht, rfl⟩⟩
      have he : g.val (Quotient.out (QuotientGroup.mk (e t * y) : P ⧸ U)) = 0 := congrFun h0 j
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (e t * y)
      rw [hk, rg _ _ k.property, zg] at he
      exact (mul_eq_zero.mp he).resolve_left (Units.ne_zero _)
    · exact sg y (not_exists.mp hy)
  obtain ⟨s, hs'⟩ := ev.exists_leftInverse_of_injective hi
  let δ (j : ↥S) : ↥S → ℂ := fun k => if j = k then 1 else 0
  refine ⟨↥S, inferInstance, a, fun j => ⟨(s (δ j)).val, (s (δ j)).property.1⟩, ?_⟩
  intro x y
  let g : W := ⟨f x, hf x, hr x, hz x, fun y hy => by
    by_contra hn
    obtain ⟨t, ht⟩ := hs x y hn
    exact hy t ht⟩
  let p : W →ₗ[ℂ] ℂ := (LinearMap.proj y).comp W.subtype
  have he : s (ev g) = g := DFunLike.congr_fun hs' g
  change p g = _
  rw [← he]
  exact LinearMap.pi_apply_eq_sum_univ (p.comp s) (ev g)

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom Component.pointTopology RationalTest.component_group

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {Lv : TransferLevels G}
  (i : G.Index) {A : CentralDatum F (G.component i).G}

set_option quotPrecheck false in
local notation "H" => (G.component i).G
local notation "B" => AdelicGroupPoints F H
local notation "Bf" => FiniteAdelicGroupPoints F H

/-- Replace one finite coordinate, leaving every other one unchanged. -/
def replaceAt (p : FinitePlace F) (x : B) (y : point i (.inr p)) : B :=
  x * ins i (.inr p) ((coord i (.inr p) x)⁻¹ * y)

@[simp] theorem replaceAt_self (p : FinitePlace F) (x : B) :
    replaceAt i p x (coord i (.inr p) x) = x := by
  rw [replaceAt, inv_mul_cancel, map_one, mul_one]

@[simp] theorem coord_replaceAt (p : FinitePlace F) (x : B) (y : point i (.inr p)) :
    coord i (.inr p) (replaceAt i p x y) = y := by
  rw [replaceAt, map_mul, coord_ins, mul_inv_cancel_left]

theorem coord_replaceAt_ne {p : FinitePlace F} {v : Place F} (h : v ≠ .inr p) (x : B)
    (y : point i (.inr p)) : coord i v (replaceAt i p x y) = coord i v x := by
  rw [replaceAt, map_mul, coord_ins_ne i h, mul_one]

/-- Interpolation applies uniformly to the finite slices of the full extension. -/
theorem finite_expansion (Lv : TransferLevels G) (hA : Matches Z ζ i A)
    (d : Correction A) (g : A.D.ordinary.space) (p : FinitePlace F) :
    ∃ (J : Type) (_ : Fintype J) (a : J → point i (.inr p))
      (φ : J → (Lv.tests ζ (.inr p)).componentTests (label i (.inr p))),
      ∀ x : B, d.full g.val x = ∑ j, d.full g.val (replaceAt i p x (a j)) *
        (φ j).val (coord i (.inr p) x) := by
  let v : Place F := .inr p
  let e := rationalPoints.map ((Z.localTorus v).embed (label i v))
  let C := coord i v '' tsupport g.val
  have hc : IsCompact C := (A.D.isTest g).2.1.image (continuous_coord i v)
  let f (x : B) (y : point i v) := d.full g.val (replaceAt i p x y)
  obtain ⟨R, _, hR⟩ := d.full_right g
  let U := R.toSubgroup.comap ((finite F H).toMonoidHom.comp (ins i v))
  have ho : IsOpen (U : Set (point i v)) := R.isOpen.preimage
    ((finite F H).continuous.comp (continuous_ins i v))
  have hr (x : B) (y : point i v) (k : point i v) (hk : k ∈ U) : f x (y * k) = f x y := by
    have he : ofFinite F H (finite F H (ins i v k)) = ins i v k :=
      ofFinite_finite_of_atPlace_inl fun w =>
        atPlace_ofPlace_of_ne F H (.inr p) (.inl w) (by simp) _
    have h := hR (finite F H (ins i v k)) hk (replaceAt i p x y)
    rw [he] at h
    simpa only [f, replaceAt, ← mul_assoc, map_mul, v] using h
  have hz (x : B) (t : Z.LocalPoints v) (y : point i v) :
      f x (e t * y) = ((ζ.localCharacter v t)⁻¹ : ℂˣ).val * f x y := by
    have hm : Commute (e t) (coord i v x)⁻¹ :=
      (Lv.tests ζ v).central (label i v) t _
    have hc' : Commute (ins i v (e t)) x := by
      let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
      have hmem : ins i v (e t) ∈ A.Z := by
        rw [hA.image]
        exact ⟨_, (ins_embed i v t).symm⟩
      exact (Subgroup.mem_center_iff.mp (A.central hmem) x).symm
    have he : replaceAt i p x (e t * y) = ins i v (e t) * replaceAt i p x y := by
      change x * ins i v ((coord i v x)⁻¹ * (e t * y)) =
        ins i v (e t) * (x * ins i v ((coord i v x)⁻¹ * y))
      rw [← mul_assoc (coord i v x)⁻¹, ← hm.eq, mul_assoc, map_mul, ← mul_assoc,
        ← hc'.eq, mul_assoc]
    unfold f
    rw [he]
    exact central_ins i hA d _ v t _
  have hs (x : B) (y : point i v) (hy : f x y ≠ 0) : ∃ t, e t * y ∈ C := by
    obtain ⟨z, hz⟩ := d.full_support g.val (replaceAt i p x y) hy
    obtain ⟨t, ht⟩ := move i hA z v
    refine ⟨t, _, subset_tsupport _ hz, ?_⟩
    change coord i (.inr p) (_ * _) = _
    rw [map_mul, coord_replaceAt, ← ht]
  have hf (x : B) : f x ∈ (Lv.tests ζ v).componentTests (label i v) := by
    refine ⟨?_, hz x, C, hc, hs x⟩
    change IsLocallyConstant (f x)
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    have hc' : Continuous (fun z => y⁻¹ * z) := continuous_const.mul continuous_id
    have hm : y⁻¹ * y ∈ U := by rw [inv_mul_cancel]; exact U.one_mem
    filter_upwards [(ho.preimage hc').mem_nhds (x := y) hm] with z h
    simpa only [mul_inv_cancel_left] using hr x y (y⁻¹ * z) h
  obtain ⟨J, hJ, a, φ, h⟩ := interpolate U ho C hc e (fun t => (ζ.localCharacter v t)⁻¹)
    _ f hf hr hz hs
  refine ⟨J, hJ, a, φ, fun x => ?_⟩
  simpa only [f, v, replaceAt_self] using h x (coord i v x)

variable (L : A.Level)
set_option quotPrecheck false in
local notation "P" => ↥L.V.toRight
set_option quotPrecheck false in
local notation "X" => ↥(localDomain L.V A.Z)
local notation "ι" => ofPlaces F H L.V

private theorem elementary (Lv : TransferLevels G) (ζ : Z.Character)
    (f : (Lv.tests ζ).infinite.componentTests (jointLabel i))
    (φ : ∀ p : P, (Lv.tests ζ (.inr p.val)).componentTests (label i (.inr p.val))) :
    (fun x : X => f.val (fun w => coord i (.inl w) (ι x.val)) *
      ∏ p : P, (φ p).val (coord i (.inr p.val) (ι x.val))) ∈
        (level (coordinates Lv ζ) i L).range := by
  let t : ∀ b : ↥(blocks L.V), (Lv.tests ζ).Local b.val
    | ⟨none, _⟩ => Pi.single (jointLabel i) f
    | ⟨some p, hp⟩ => Pi.single (label i (.inr p))
        (φ ⟨p, Finset.mem_toRight.mpr ((some_mem_blocks L.V p).mp hp)⟩)
  refine ⟨PiTensorProduct.tprod ℂ t, ?_⟩
  funext x
  rw [level_tprod, RealizedTests.LocalLabels.prod_blocks]
  apply congrArg₂ (· * ·)
  · change ((Pi.single (jointLabel i) f : (Lv.tests ζ).infinite.Test) (jointLabel i)).val
      (fun w => coord i (.inl w) (ι x.val)) = _
    erw [Pi.single_eq_same]
  · apply Finset.prod_congr rfl
    intro p _
    change ((Pi.single (label i (.inr p.val)) (φ p) : (Lv.tests ζ (.inr p.val)).Test)
      (label i (.inr p.val))).val (coord i (.inr p.val) (ι x.val)) = _
    erw [Pi.single_eq_same]

private theorem pair_eq_of_coords (x y : B)
    (hf : ∀ p : FinitePlace F, coord i (.inr p) x = coord i (.inr p) y) :
    x = pair F H (infinite F H x) (finite F H y) := by
  refine ext_infinite_finitePlace F H (by rw [infinite_pair]) fun p => ?_
  have he : atFinitePlace F H p x = atFinitePlace F H p y := by
    have h := congrArg ((G.localization (.inr p)).component i).toPlacePoints (hf p)
    rw [toPlacePoints_atPlace, toPlacePoints_atPlace] at h
    exact h
  change atFinitePlace F H p x = atFinitePlace F H p _
  rw [he, atFinitePlace_eq_finite, atFinitePlace_eq_finite, finite_pair]

/-- Interpolate one finite variable at a time. In the induction, the
coordinates in `s` remain free. At the other finite places the argument
of the projection is fixed and local tests provide the varying factors. -/
private theorem interpolate_level (hA : Matches Z ζ i A) (hK : ArchFits (coordinates Lv ζ) i A)
    (d : Correction A) (g : A.D.ordinary.space) (s : Finset P)
    (y : X → B) (harch : ∀ x w, coord i (.inl w) (y x) = coord i (.inl w) (ι x.val))
    (hy : ∀ p ∈ s, ∀ x, coord i (.inr p.val) (y x) = coord i (.inr p.val) (ι x.val))
    (hc : ∀ p : FinitePlace F, (∀ hp : p ∈ L.V.toRight, (⟨p, hp⟩ : P) ∉ s) →
      ∀ x, coord i (.inr p) (y x) = coord i (.inr p) (y 1))
    (φ : ∀ p : P, (Lv.tests ζ (.inr p.val)).componentTests (label i (.inr p.val))) :
    (fun x => d.full g.val (y x) * ∏ p ∈ sᶜ, (φ p).val (coord i (.inr p.val) (ι x.val))) ∈
      (level (coordinates Lv ζ) i L).range := by
  induction s using Finset.induction_on generalizing y φ with
  | empty =>
    let b := finite F H (y 1)
    let f : (Lv.tests ζ).infinite.componentTests (jointLabel i) :=
      ⟨_, joint_test i hA hK d g b⟩
    have he (x : X) : y x = pair F H (assemble i (fun w => coord i (.inl w) (ι x.val))) b := by
      have h : assemble i (fun w => coord i (.inl w) (ι x.val)) = infinite F H (y x) := by
        simp_rw [← harch x]
        exact assemble_coord i _
      rw [h]
      exact pair_eq_of_coords i _ (y 1) fun p => hc p (by simp) x
    rw [Finset.compl_empty]
    simp_rw [he]
    exact elementary i L Lv ζ f φ
  | insert p s hp ih =>
    obtain ⟨J, hJ, a, ψ, hψ⟩ := finite_expansion i Lv hA d g p.val
    let y' (j : J) (x : X) := replaceAt i p.val (y x) (a j)
    let φ' (j : J) := Function.update φ p (ψ j)
    let T (j : J) (x : X) := d.full g.val (y' j x) *
      ∏ q ∈ sᶜ, (φ' j q).val (coord i (.inr q.val) (ι x.val))
    have hm (j : J) : T j ∈ (level (coordinates Lv ζ) i L).range := by
      refine ih (y' j) ?_ ?_ ?_ (φ' j)
      · intro x w
        dsimp only [y']
        rw [coord_replaceAt_ne i (by simp), harch]
      · intro q hq x
        have hqp : q.val ≠ p.val := fun h => hp ((show q = p from Subtype.ext h) ▸ hq)
        dsimp only [y']
        rw [coord_replaceAt_ne i (by simpa using hqp)]
        exact hy q (Finset.mem_insert_of_mem hq) x
      · intro q hq x
        by_cases eq : q = p.val
        · subst q; simp only [y', coord_replaceAt]
        simp only [y', coord_replaceAt_ne i (p := p.val) (v := .inr q) (by simpa using eq)]
        refine hc q ?_ x
        intro hq'
        rw [Finset.mem_insert, not_or]
        exact ⟨fun he => eq (congrArg Subtype.val he), hq hq'⟩
    suffices (fun x => d.full g.val (y x) *
        ∏ q ∈ (insert p s)ᶜ, (φ q).val (coord i (.inr q.val) (ι x.val))) =
        ∑ j, T j by
      rw [this]
      exact Submodule.sum_mem _ fun j _ => hm j
    funext x
    rw [hψ (y x), Finset.sum_mul, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy p (Finset.mem_insert_self _ _) x, mul_assoc]
    unfold T
    rw [← Finset.insert_compl_insert hp, Finset.prod_insert (by simp)]
    simp only [φ', Function.update_self, y']
    refine congrArg (fun z : ℂ => d.full g.val (replaceAt i p.val (y x) (a j)) *
      ((ψ j).val (coord i (.inr p.val) (ι x.val)) * z)) ?_
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqp : q ≠ p := fun he => (Finset.mem_compl.mp hq) (Finset.mem_insert.mpr (.inl he))
    rw [Function.update_of_ne hqp]

/-- The projected slice at an arbitrary level is the evaluation of a tensor. -/
theorem levelSlice_mem_range (hA : Matches Z ζ i A) (hK : ArchFits (coordinates Lv ζ) i A)
    (g : A.D.ordinary.space) :
    levelSlice L (A.D.toNormOne g) ∈ (level (coordinates Lv ζ) i L).range := by
  obtain ⟨d⟩ := correction_of_image A (G.component i).reductive
    Z.induced.isTorus.isConnectedReductive_of_fieldSplitting (Z.embed i) hA.image
  have hc (p : FinitePlace F) (h : ∀ hp : p ∈ L.V.toRight, (⟨p, hp⟩ : P) ∉ Finset.univ)
      (x : X) : coord i (.inr p) (ι x.val) = coord i (.inr p) (ι (1 : X).val) := by
    have hp : Sum.inr p ∉ L.V := fun he => h (Finset.mem_toRight.mpr he) (Finset.mem_univ _)
    apply toPlacePoints_injective ((G.localization (.inr p)).component i)
    rw [toPlacePoints_atPlace, toPlacePoints_atPlace, atPlace_ofPlaces_of_notMem F H _ hp,
      atPlace_ofPlaces_of_notMem F H _ hp]
  have h := interpolate_level i L hA hK d g Finset.univ (fun x => ι x.val)
    (fun _ _ => rfl) (fun _ _ _ => rfl) hc (fun _ => 0)
  have he (x : X) : d.full g.val (ι x.val) = levelSlice L (A.D.toNormOne g) x :=
    d.full_eq g (levelInclusion L x)
  simpa only [Finset.compl_univ, Finset.prod_empty, mul_one, he] using h

end Langlands.Stabilization.Ordinary.RealizedLevels.Coverage
