import Langlands.Geometry.Manifold.LinearLieGroup.ProductDecomposition
import Langlands.Representation.RealReductive.TorusCentralizerPolynomial
import Langlands.Representation.RealReductive.TorusCentralizerStatement
import Langlands.Representation.RealReductive.TorusCentralizerWeights

/-! # Zariski density of the real identity component of a hull centralizer -/

noncomputable section

set_option autoImplicit false

open scoped Topology
open Filter Module NormedSpace Set Langlands.LinearLieGroup Langlands.Shimura

namespace Langlands.RealReductive

universe u v

namespace TorusCentralizer

section Subgroup

variable {A : Type u} [Ring A]

private def centralizerIn (H : Subgroup Aˣ) (S : Set A) : Subgroup Aˣ where
  carrier := {u | u ∈ H ∧ ∀ X ∈ S, Commute (u : A) X}
  mul_mem' {_u _w} hu hw := ⟨H.mul_mem hu.1 hw.1, fun X hX =>
    (hu.2 X hX).mul_left (hw.2 X hX)⟩
  one_mem' := ⟨H.one_mem, fun X _ => Commute.one_left X⟩
  inv_mem' {_u} hu := ⟨H.inv_mem hu.1, fun X hX => (hu.2 X hX).units_inv_left⟩

@[simp] private theorem mem_centralizerIn {H : Subgroup Aˣ} {S : Set A} {u : Aˣ} :
    u ∈ centralizerIn H S ↔ u ∈ H ∧ ∀ X ∈ S, Commute (u : A) X := Iff.rfl

private theorem isClosed_centralizerIn [TopologicalSpace A] [T2Space A]
    [SeparatelyContinuousMul A] {H : Subgroup Aˣ} (hH : IsClosed (H : Set Aˣ)) (S : Set A) :
    IsClosed (centralizerIn H S : Set Aˣ) := by
  have he : (centralizerIn H S : Set Aˣ) = (H : Set Aˣ) ∩ Units.val ⁻¹' Set.centralizer S := by
    ext x
    simp only [SetLike.mem_coe, mem_centralizerIn, mem_inter_iff, mem_preimage,
      Set.mem_centralizer_iff, commute_iff_eq, eq_comm]
  rw [he]
  exact hH.inter ((Set.isClosed_centralizer S).preimage Units.continuous_val)

end Subgroup

section Density

variable {A : Type u} [Ring A] [Algebra ℝ A] [TopologicalSpace A]

private def IdentityComponentZariskiDense (H : Subgroup Aˣ) : Prop :=
  ∀ p ∈ polynomialFunctions A,
    (∀ u ∈ connectedComponent (1 : H), p (u : Aˣ) = 0) → ∀ u ∈ H, p (u : A) = 0

end Density

section Single

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

omit [FiniteDimensional ℝ A] in
private theorem exp_mem_centralizer_identityComponent {H : Subgroup Aˣ} {L : Submodule ℝ A}
    (e : IsExpLieAlgebra H L) {X z : A} (hz : z ∈ L) (hc : Commute z X) :
    ∃ c : centralizerIn H {X}, c ∈ connectedComponent (1 : centralizerIn H {X}) ∧
      ((c : Aˣ) : A) = exp z := by
  let c (t : ℝ) : centralizerIn H {X} := ⟨expUnit A (t • z),
    ⟨e.expUnit_mem _ (L.smul_mem t hz), fun Y hY => by
      rw [mem_singleton_iff.mp hY, coe_expUnit]
      exact (hc.smul_left t).exp_left⟩⟩
  have he : Continuous c :=
    ((continuous_expUnit A).comp (continuous_id.smul continuous_const)).subtype_mk _
  have hzero : c 0 = 1 := by
    apply Subtype.ext
    apply Units.ext
    simp [c]
  refine ⟨c 1, (isPreconnected_range he).subset_connectedComponent ⟨0, hzero⟩ (mem_range_self 1), ?_⟩
  simp [c]

omit [CompleteSpace A] [FiniteDimensional ℝ A] in
private theorem bijective_eliminationMap_at_centralizer {X : A} {g : Aˣ}
    (hg : Commute (g : A) X)
    (hcompl : IsCompl (weights (commutator X) (Iio 0)) (weights (commutator X) (Ici 0))) :
    Function.Bijective (eliminationMap (Submodule.projectionOnto _ _ hcompl) (g : A)) := by
  let N := weights (commutator X) (Iio 0)
  let P := Submodule.projectionOnto _ _ hcompl
  have hg₀ := (mem_eigenspace_zero_iff X _).mpr hg
  have hgi₀ := (mem_eigenspace_zero_iff X _).mpr hg.units_inv_left
  have hfix (y : N) : (eliminationMap P (g : A) y : A) = (y : A) * (g : A) :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left hcompl
      (weights_mul_zero y.property hg₀))
  refine ⟨fun y z he => ?_, fun y => ?_⟩
  · apply Subtype.ext
    have h := congrArg Subtype.val he
    rw [hfix y, hfix z] at h
    simpa only [mul_assoc, g.mul_inv, mul_one] using congrArg (· * (↑g⁻¹ : A)) h
  · let z : N := ⟨(y : A) * (↑g⁻¹ : A), weights_mul_zero y.property hgi₀⟩
    refine ⟨z, Subtype.ext ?_⟩
    rw [hfix z]
    change ((y : A) * (↑g⁻¹ : A)) * (g : A) = (y : A)
    rw [mul_assoc, g.inv_mul, mul_one]

private theorem dense_centralizer_single (σ : AlgebraInvolution ℝ A) (hσ : σ.IsPositive)
    {H : Subgroup Aˣ} (hH : IsClosed (H : Set Aˣ)) {X : A} (hX : σ X = X)
    (hcurve : ∀ t : ℝ, expUnit A (t • X) ∈ H) (hdense : IdentityComponentZariskiDense H) :
    IdentityComponentZariskiDense (centralizerIn H {X}) := by
  -- Split the ambient algebra and the Lie algebra by the sign of the commutator weight.
  let L := lieSubmodule H hH
  let e := isExpLieAlgebra_of_isClosed H hH
  let D := commutator X
  have hXₗ : X ∈ L := (mem_lieSubmodule hH).mpr hcurve
  have hL : ∀ a ∈ L, D a ∈ L := fun _ ha => mul_sub_mul_mem_lieSubmodule hH hXₗ ha
  let E : Module.End ℝ L := D.restrict hL
  obtain ⟨hspan, hLspan⟩ := commutator_eigenspaces_span σ hσ hX hL
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ici 0) := Set.disjoint_left.mpr fun _ h h' =>
    not_lt_of_ge (mem_Ici.mp h') (mem_Iio.mp h)
  have hamp := isCompl_weights D hspan hdisj Iio_union_Ici
  have hLcompl := isCompl_weights E hLspan hdisj Iio_union_Ici
  have hzero : IsCompl (D.eigenspace 0) (weights D ({0}ᶜ : Set ℝ)) := by
    rw [← weights_singleton]
    exact isCompl_weights D hspan disjoint_compl_right (union_compl_self _)
  let N := weights D (Iio 0)
  let P : A →ₗ[ℝ] N := Submodule.projectionOnto _ _ hamp
  let Q : A →ₗ[ℝ] A := Submodule.projection _ _ hzero
  let Lneg := (weights E (Iio 0)).map L.subtype
  let Lnonneg := (weights E (Ici 0)).map L.subtype
  have hLneg : Lneg ≤ N := map_weights_restrict_le D hL (Iio 0)
  have hLnonneg : Lnonneg ≤ weights D (Ici 0) := map_weights_restrict_le D hL (Ici 0)
  have hLsum : L ≤ Lneg ⊔ Lnonneg := by
    change L ≤ (weights E (Iio 0)).map L.subtype ⊔ (weights E (Ici 0)).map L.subtype
    rw [← Submodule.map_sup, hLcompl.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  have hQ (b : A) (hb : b ∈ Lnonneg) : Q b ∈ L := by
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hb
    rw [weights_nonneg] at hz
    obtain ⟨z₀, hz₀, zp, hzp, rfl⟩ := Submodule.mem_sup.mp hz
    have hz₀' : (z₀ : A) ∈ D.eigenspace 0 := D.eigenspace_restrict_le_eigenspace hL 0
      (Submodule.mem_map_of_mem (f := L.subtype) hz₀)
    have hzp' : (zp : A) ∈ weights D ({0}ᶜ : Set ℝ) :=
      weights_mono D (fun _ h => by simpa using ne_of_gt h)
        (map_weights_restrict_le D hL (Ioi 0) (Submodule.mem_map_of_mem (f := L.subtype) hzp))
    change Q ((z₀ : A) + (zp : A)) ∈ L
    rw [map_add, Submodule.projection_apply_of_mem_left hzero hz₀',
      (Submodule.projection_apply_eq_zero_iff hzero).mpr hzp', add_zero]
    exact z₀.property
  have hmaple (U : Submodule ℝ L) : U.map L.subtype ≤ L :=
    LinearMap.map_le_range.trans_eq L.range_subtype
  obtain ⟨O, α, β, hO, h1, _, _, hαβ, hfactor⟩ := e.exists_exp_mul_exp
    (hmaple (weights E (Iio 0))) (hmaple (weights E (Ici 0))) hLsum
    (hamp.disjoint.mono hLneg hLnonneg)
  intro p hp hp₀ g hg
  obtain ⟨d, numerator, hnp, hn, hd⟩ := exists_eliminationNumerator P Q
  obtain ⟨n, q, hq⟩ := exists_polynomial_substitution d numerator hnp hp
  -- On the local product chart the numerator comes from a centralizing exponential.
  have hnear : ∀ᶠ u : H in 𝓝 (1 : H), q.val (u : Aˣ) = 0 := by
    have hO₁ := (hO.preimage (continuous_val_val H)).mem_nhds
      (show (1 : H) ∈ (fun u : H => ((u : Aˣ) : A)) ⁻¹' O from h1)
    filter_upwards [hO₁] with u hu
    let x := ((u : Aˣ) : A)
    let a := α x
    let b := β x
    have hab : exp a * exp b = x := hfactor (u : Aˣ) u.property hu
    have ha : a ∈ N := hLneg (hαβ x).1
    have hb : b ∈ Lnonneg := (hαβ x).2
    let y : N := ⟨exp (-a) - 1, exp_sub_one_mem_negative (N.neg_mem ha)⟩
    have hy : (1 + (y : A)) * x = exp b := by
      have hy₁ : 1 + (y : A) = exp (-a) := by
        change 1 + (exp (-a) - 1) = _
        abel
      rw [hy₁, ← hab, ← mul_assoc, ← exp_add_of_commute' (Commute.neg_left (Commute.refl a)),
        neg_add_cancel, exp_zero, one_mul]
    obtain ⟨hbexp, hQexp⟩ := exp_nonnegative_and_project hzero (hLnonneg hb)
    have hy' : eliminationMap P x y = -P x := by
      have h := congrArg P hy
      rw [add_mul, one_mul, map_add, (Submodule.projectionOnto_apply_eq_zero_iff hamp).mpr hbexp] at h
      exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans h)
    have hnum : numerator x = d.val x • exp (Q b) := by
      rw [hn x y hy', hy]
      exact congrArg (d.val x • ·) hQexp
    obtain ⟨c, hc, hcv⟩ := exp_mem_centralizer_identityComponent e (hQ b hb)
      ((mem_eigenspace_zero_iff X _).mp (Submodule.projection_apply_mem hzero b))
    have hpc : p (exp (Q b)) = 0 := hcv ▸ hp₀ c hc
    change q.val x = 0
    rw [hq x _ hnum, hpc, mul_zero]
  -- At a centralizing unit the elimination map is invertible and the projection fixes it.
  have hqg := hdense q.val q.property (polynomial_zero_on_identityComponent e q.property hnear)
    g (mem_centralizerIn.mp hg).1
  have hgX := (mem_centralizerIn.mp hg).2 X (mem_singleton X)
  have hg₀ := (mem_eigenspace_zero_iff X _).mpr hgX
  have hPg : P (g : A) = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hamp).mpr
    (eigenspace_le_weights (mem_Ici.mpr (le_refl (0 : ℝ))) hg₀)
  have hnum : numerator (g : A) = d.val (g : A) • (g : A) := by
    have helim : eliminationMap P (g : A) 0 = -P (g : A) := by rw [map_zero, hPg, neg_zero]
    have hQg : Q (g : A) = (g : A) := Submodule.projection_apply_of_mem_left hzero hg₀
    simpa only [ZeroMemClass.coe_zero, add_zero, one_mul, hQg] using hn (g : A) 0 helim
  have hdg : d.val (g : A) ≠ 0 := hd _ (bijective_eliminationMap_at_centralizer hgX hamp)
  rw [hq _ _ hnum] at hqg
  exact (mul_eq_zero.mp hqg).resolve_left (pow_ne_zero _ hdg)

private theorem dense_centralizer_finset (σ : AlgebraInvolution ℝ A) (hσ : σ.IsPositive)
    {H : Subgroup Aˣ} (hH : IsClosed (H : Set Aˣ)) (hdense : IdentityComponentZariskiDense H)
    (s : Finset A) (hs : ∀ X ∈ s, σ X = X ∧ ∀ t : ℝ, expUnit A (t • X) ∈ H)
    (hcomm : ∀ X ∈ s, ∀ Y ∈ s, Commute X Y) :
    IdentityComponentZariskiDense (centralizerIn H (s : Set A)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : centralizerIn H (∅ : Set A) = H := by ext u; simp
    simpa only [Finset.coe_empty, h] using hdense
  | insert X s hXs ih =>
    have hs' (Y : A) (hY : Y ∈ s) := hs Y (Finset.mem_insert_of_mem hY)
    have hcomm' (Y : A) (hY : Y ∈ s) (Z : A) (hZ : Z ∈ s) :=
      hcomm Y (Finset.mem_insert_of_mem hY) Z (Finset.mem_insert_of_mem hZ)
    have hX := hs X (Finset.mem_insert_self _ _)
    have hcurve (t : ℝ) : expUnit A (t • X) ∈ centralizerIn H (s : Set A) := by
      refine ⟨hX.2 t, fun Y hY => ?_⟩
      rw [coe_expUnit]
      have hc := hcomm X (Finset.mem_insert_self _ _) Y (Finset.mem_insert_of_mem hY)
      exact (hc.smul_left t).exp_left
    have hC : centralizerIn (centralizerIn H (s : Set A)) {X} =
        centralizerIn H ((insert X s : Finset A) : Set A) := by
      ext u
      simp only [mem_centralizerIn, Finset.coe_insert, forall_mem_insert, forall_mem_singleton]
      tauto
    rw [← hC]
    exact dense_centralizer_single σ hσ (isClosed_centralizerIn hH _) hX.1 hcurve (ih hs' hcomm')

end Single

end TorusCentralizer

open TorusCentralizer in
/-- The identity component of the centralizer of the commuting symmetric Lie elements
is Zariski dense in the centralizer in the real hull. -/
theorem hullTorusCentralizer : HullTorusCentralizerStatement.{u, v} := by
  intro A _ _ _ _ _ G _ _ _ R S hR hS hcomm
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := moduleNormedRing_completeSpace A
  have hfg : (Submodule.span ℝ S).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp hfg
  have hC : R.hullCentralizer S = centralizerIn R.hull (s : Set A) := by
    ext u
    rw [R.mem_hullCentralizer, mem_centralizerIn]
    refine and_congr_right fun _ => ⟨fun h X hX => h X (hs hX), fun h X hX => ?_⟩
    have hle : Submodule.span ℝ (s : Set A) ≤ (commutator (u : A)).eigenspace 0 :=
      Submodule.span_le.mpr fun Y hY => (mem_eigenspace_zero_iff _ _).mpr (h Y hY).symm
    exact ((mem_eigenspace_zero_iff _ _).mp (hle (hspan ▸ Submodule.subset_span hX))).symm
  change IdentityComponentZariskiDense (R.hullCentralizer S)
  rw [hC]
  refine dense_centralizer_finset R.dagger R.dagger_isPositive R.isClosed_hull hR.2 s ?_ ?_
  · intro X hX
    obtain ⟨hXlie, hXdagger⟩ := hS X (hs hX)
    refine ⟨hXdagger, fun t => ?_⟩
    obtain ⟨g, hg⟩ := R.mem_lieAlgebra.mp hXlie t
    have he : R.toUnits g = expUnit A (t • X) := Units.ext (hg.trans (coe_expUnit A _).symm)
    exact he ▸ R.toUnits_mem_hull g
  · exact fun X hX Y hY => hcomm X (hs hX) Y (hs hY)

end Langlands.RealReductive
