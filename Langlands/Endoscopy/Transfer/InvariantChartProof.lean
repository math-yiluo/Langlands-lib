import Langlands.Endoscopy.Transfer.InvariantChart
import Langlands.Endoscopy.Transfer.IntegralConjugacyProof
import Langlands.Endoscopy.LieKernel.AmbientExponentialProof
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.GroupScheme.MatrixRepresentation.CoordinateLineWeightPositivity
import Langlands.GroupScheme.MatrixRepresentation.RationalDualConjugateIrreducibility
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension
import Langlands.GroupScheme.Lie.RepresentationSubquotient

/-! # Gluing ordinary small exponential charts in all bases -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology NormedSpace
open scoped CategoryTheory.MonObj Matrix.Norms.Elementwise
namespace Langlands.Endoscopy.Transfer.Exponential
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.MatrixRepresentation
open Langlands.AlgebraicGeometry.PointTopology Langlands.CharZeroLocalField
open SimultaneousTransfer Weighted Weighted.LocalExp Weighted.RationalLie
open LieKernel.AmbientExponentialProof
open scoped SimultaneousTransfer.PointInstances Weighted.RationalLie
attribute [local instance] actualDescentLieTop
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

local notation "Mat" n:arg F:arg => Matrix (Fin n) (Fin n) F

namespace InvariantChart

section Rep
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {n : ℕ} (ρ : MatrixRepresentation G (Fin n))

private abbrev generators := Algebra.adjoin (CommRingCat.of F)
  (Set.range fun p : Fin n × Fin n => representationCoefficients G ρ p.1 p.2)

private theorem generators_le (g : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶
    (GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X) :
    generators (ρ.conjugate g) ≤ generators ρ := by
  apply Algebra.adjoin_le
  rintro _ ⟨⟨i, j⟩, rfl⟩
  let A := generators ρ
  have h (i j : Fin n) : representationCoefficients G ρ i j ∈ A :=
    Algebra.subset_adjoin ⟨(i, j), rfl⟩
  let B := (standard (Fin n) (CommRingCat.of F)).rationalMatrix g
  let M := Matrix.GeneralLinearGroup.map
    (algebraMap (CommRingCat.of F) (coordinateAlgebra G)) B
  change representationCoefficients G (ρ.conjugate g) i j ∈ A
  rw [representationCoefficients, conjugate_affineMatrix, affineMatrix_constantPoint,
    Units.val_mul, Units.val_mul]
  change (M.val * representationCoefficients G ρ * (M⁻¹).val) i j ∈ A
  rw [Matrix.mul_apply]
  refine A.sum_mem fun k _ => A.mul_mem ?_ (A.algebraMap_mem ((B⁻¹).val k j))
  rw [Matrix.mul_apply]
  exact A.sum_mem fun l _ => A.mul_mem (A.algebraMap_mem (B.val i l)) (h l k)

private abbrev changeRep (u : (Mat n F)ˣ) :=
  ρ.conjugate (GeneralLinear.CocharacterDiagonal.rationalMatrixPoint u)

omit [IsAffineHom G.X.hom] in
private theorem closed_change (hρ : IsClosedSubgroup ρ) (u : (Mat n F)ˣ) :
    IsClosedSubgroup (changeRep ρ u) := by
  let e := (GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).innerIso
    (GeneralLinear.CocharacterDiagonal.rationalMatrixPoint u)
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have : IsIso e.hom.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map e.hom.hom.hom))
  change IsClosedImmersion (ρ.hom.hom.left ≫ e.hom.hom.hom.left)
  infer_instance

private theorem generates (h : generators ρ = ⊤) (u : (Mat n F)ˣ) :
    generators (changeRep ρ u) = ⊤ := by
  have a := generators_le (changeRep ρ u)
    (GeneralLinear.CocharacterDiagonal.rationalMatrixPoint u)⁻¹
  rw [changeRep, conjugate_inv, h] at a
  exact top_unique a

omit [IsAffineHom G.X.hom] in
private theorem changed_rational (u : (Mat n F)ˣ) (g : rationalPoints G) :
    ((changeRep ρ u).rationalMatrix g).val = u.val * (ρ.rationalMatrix g).val * (u⁻¹).val := by
  rw [changeRep, conjugate_rationalMatrix, standard_rationalMatrix_rationalMatrixPoint]
  rfl

private theorem changed_diff (u : (Mat n F)ˣ) (X : Space G) :
    (changeRep ρ u).kernelDifferential F X = u.val * ρ.kernelDifferential F X * (u⁻¹).val := by
  have h : Intertwines ρ (changeRep ρ u) u.val := by
    intro A x
    rw [changeRep, conjugate_affineMatrix, affineMatrix_constantPoint,
      standard_rationalMatrix_rationalMatrixPoint]
    let U := Matrix.GeneralLinearGroup.map (algebraMap F A) u
    change U.val * _ = (U * ρ.affineMatrix A x * U⁻¹).val * U.val
    rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]
  rw [kernelDifferential_apply, kernelDifferential_apply, h.tangentMatrix,
    mul_assoc, Units.mul_inv, mul_one]

private theorem changed_adjoint (g : rationalPoints G) (X : Space G) :
    ∃ u : (Mat n F)ˣ,
      ρ.kernelDifferential F (g • X) = u.val * ρ.kernelDifferential F X * (u⁻¹).val := by
  exact ⟨_, ρ.tangentMatrix_conjugation F (AffineWeil.sectionsCoeffEquiv F G g) X.toMul⟩

end Rep

/-- The chosen charts only have to cover the two sets. Their larger open
sources and targets allow the local continuity argument on the subtypes. -/
private theorem glue {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : I → OpenPartialHomeomorph X Y) (U : Set X) (V : Set Y)
    (hU : ∀ x : U, ∃ i, x.val ∈ (e i).source ∧ e i x.val ∈ V)
    (hV : ∀ y : V, ∃ i, y.val ∈ (e i).target ∧ (e i).symm y.val ∈ U)
    (hF : ∀ i j x, x ∈ (e i).source → x ∈ (e j).source → e i x = e j x)
    (hB : ∀ i j x z, x ∈ (e i).source → z ∈ (e j).source → e i x = e j z → x = z) :
    ∃ E : U ≃ₜ V, ∀ x : U, ∃ i, x.val ∈ (e i).source ∧ (E x).val = e i x.val := by
  choose a ha ha' using hU
  choose b hb hb' using hV
  let f : U → V := fun x => ⟨e (a x) x.val, ha' x⟩
  let g : V → U := fun y => ⟨(e (b y)).symm y.val, hb' y⟩
  have hf (x : U) (i : I) (h : x.val ∈ (e i).source) : e i x.val = (f x).val :=
    hF _ _ _ h (ha x)
  have hg (y : V) (i : I) (h : y.val ∈ (e i).target) : (e i).symm y.val = (g y).val := by
    apply hB i (b y) _ _ ((e i).map_target h) ((e (b y)).map_target (hb y))
    exact ((e i).right_inv h).trans ((e (b y)).right_inv (hb y)).symm
  have hgf : Function.LeftInverse g f := by
    intro x
    exact Subtype.ext ((hg (f x) (a x) ((e (a x)).map_source (ha x))).symm.trans
      ((e (a x)).left_inv (ha x)))
  have hfg : Function.RightInverse g f := by
    intro y
    exact Subtype.ext ((hf (g y) (b y) ((e (b y)).map_target (hb y))).symm.trans
      ((e (b y)).right_inv (hb y)))
  have cf : Continuous (fun x : U => (f x).val) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (((e (a x)).continuousAt (ha x)).comp (x := x) continuousAt_subtype_val).congr
    filter_upwards [continuousAt_subtype_val.preimage_mem_nhds
      ((e (a x)).open_source.mem_nhds (ha x))] with z hz
    exact hf z (a x) hz
  have cg : Continuous (fun y : V => (g y).val) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    apply (((e (b y)).continuousAt_symm (hb y)).comp (x := y) continuousAt_subtype_val).congr
    filter_upwards [continuousAt_subtype_val.preimage_mem_nhds
      ((e (b y)).open_target.mem_nhds (hb y))] with z hz
    exact hg z (b y) hz
  exact ⟨⟨⟨f, g, hgf, hfg⟩, cf.subtype_mk _, cg.subtype_mk _⟩, fun x => ⟨a x, ha x, rfl⟩⟩

section Balls
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

private theorem clopen_union {t : F} (ht : t ≠ 0) :
    letI := LocalGalois.localNormedField F
    IsClopen {A : Mat n F | ∃ u : (Mat n F)ˣ, ‖u.val * A * (u⁻¹).val‖ ≤ ‖t‖} := by
  let := LocalGalois.localNormedField F
  obtain ⟨ho, he⟩ := integralConjugacy F n
  have h := ho.preimage (show Continuous fun A : Mat n F => t⁻¹ • A from
    continuous_id.const_smul t⁻¹)
  convert h using 1
  ext A
  rw [Set.mem_preimage, he]
  apply exists_congr
  intro u
  rw [Matrix.norm_le_iff (norm_nonneg t), mul_smul_comm, smul_mul_assoc]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀
    (show 0 < ValuativeRel.valuation F t from lt_of_le_of_ne zero_le (Ne.symm
      ((map_ne_zero (ValuativeRel.valuation F)).mpr ht))), mul_one, LocalGalois.localNormedField_le]

end Balls

section Analytic
attribute [local instance] supRing supAlgebra Langlands.UltrametricMatrix.isUltrametricDist
variable {K : Type u} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
  [CompleteSpace K] {n : ℕ} {p : ℕ} [Fact p.Prime]
  {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hb : ∀ m : ℕ, R ^ (m - 1) ≤ ‖(m.factorial : K)‖)
  (hp : ‖(p : K)‖ < 1)

include hR hR1 hb hp in
private theorem scaled_limit (u : (Mat n K)ˣ) (A B : Mat n K)
    (ha : ‖u.val * A * (u⁻¹).val‖ < R)
    (he : u.val * B * (u⁻¹).val = exp (u.val * A * (u⁻¹).val)) :
    Tendsto (fun m : ℕ => ((p : K) ^ m)⁻¹ • (B ^ (p ^ m) - 1)) atTop (𝓝 A) := by
  have h := exp_scaled_limit hR hR1 hb ha hp
  rw [← he] at h
  have hu := ((tendsto_const_nhds (x := (u⁻¹).val)).mul h).mul (tendsto_const_nhds (x := u.val))
  simpa only [Units.conj_pow, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    mul_one, ← mul_assoc, Units.inv_mul, one_mul, Units.inv_mul_cancel_right] using hu

end Analytic

end InvariantChart

open InvariantChart

set_option maxHeartbeats 3200000 in
theorem invariantChart : InvariantChartStatement.{u} := by
  intro F _ _ _ _ _ G _ _ _
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let := local_nonarchimedean F
  obtain ⟨n, ρ, hρ, hgen⟩ := exists_generating_representation G
  let := supRing F n
  let := supAlgebra F n
  let : IsUltrametricDist (Mat n F) := Langlands.UltrametricMatrix.isUltrametricDist
  have : Fact (residueChar F).Prime := ⟨residueChar_prime F⟩
  obtain ⟨R, hR, hR1, hRp⟩ := exists_radius F
  have hp := residue_norm_lt_one F
  have hb := factorial_bound (norm_nat_lt_one hp) hR hR1.le hRp
  obtain ⟨t, ht, htR⟩ := NormedField.exists_norm_lt F hR
  let d := ρ.kernelDifferential F
  let r : rationalPoints G → Mat n F := fun g => (ρ.rationalMatrix g).val
  let C := fun (u : (Mat n F)ˣ) (A : Mat n F) => u.val * A * (u⁻¹).val
  let U := {X : Space G | ∃ u, ‖C u (d X)‖ ≤ ‖t‖}
  let V := {g : rationalPoints G | ∃ u, ‖C u (r g - 1)‖ ≤ ‖t‖}
  have hc := clopen_union (n := n) (norm_pos_iff.mp ht)
  have hd : Continuous d := (isEmbedding_kernelDifferential hρ.mono_overHom).continuous
  have hr : Continuous r := Units.isOpenEmbedding_val.continuous.comp
    (ρ.isClosedEmbedding_rationalMatrix hρ).continuous
  have hU : IsClopen U := hc.preimage hd
  have hV : IsClopen V := hc.preimage (hr.sub continuous_const)
  have hz : 0 ∈ U := ⟨1, by simp [d, C, ht.le]⟩
  have hi (g : rationalPoints G) (X : U) : g⁻¹ • X.val ∈ U := by
    obtain ⟨u, hu⟩ := X.property
    obtain ⟨v, hv⟩ := changed_adjoint ρ g⁻¹ X.val
    refine ⟨u * v⁻¹, ?_⟩
    dsimp only [C, d] at hu ⊢
    rw [hv, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
    simpa only [← mul_assoc, Units.inv_mul_cancel_right] using hu
  have hcharts (u : (Mat n F)ˣ) :
      ∃ e : OpenPartialHomeomorph (Space G) (rationalPoints G),
        e.source = {X | ‖C u (d X)‖ < R} ∧
        e.target = {g | ‖C u (r g - 1)‖ < R} ∧
        ∀ X ∈ e.source, IsLieExponential G X (e X) ∧
          C u (r (e X)) = exp (C u (d X)) := by
    have hσ := closed_change ρ hρ u
    obtain ⟨e, hs, ha, he⟩ := exists_chart (ρ := changeRep ρ u)
      (generates ρ hgen u) hR hR1.le hb hσ hp
    refine ⟨e, ?_, ?_, ?_⟩
    · simpa only [C, d, changed_diff] using hs
    · rw [ha]
      ext g
      change ‖((changeRep ρ u).rationalMatrix g).val - 1‖ < R ↔ ‖C u (r g - 1)‖ < R
      rw [changed_rational]
      simp only [C, r, mul_sub, sub_mul, mul_one, Units.mul_inv]
    · intro X hX
      refine ⟨(he X hX).1, ?_⟩
      dsimp only [C, r, d]
      rw [← changed_rational, ← changed_diff]
      exact (he X hX).2
  choose e hs ha he using hcharts
  have hn (u : (Mat n F)ˣ) (X : Space G) (hX : X ∈ (e u).source) :
      ‖C u (r (e u X) - 1)‖ = ‖C u (d X)‖ := by
    have h : ‖C u (d X)‖ < R := by rw [hs] at hX; exact hX
    have heq : C u (r (e u X) - 1) = C u (r (e u X)) - 1 := by
      simp only [C, mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [heq, (he u X hX).2, norm_exp_sub_one hR hR1.le hb h]
  have hsrc (X : U) : ∃ u, X.val ∈ (e u).source ∧ e u X.val ∈ V := by
    obtain ⟨u, hu⟩ := X.property
    have hx : X.val ∈ (e u).source := by rw [hs]; exact hu.trans_lt htR
    exact ⟨u, hx, u, (hn u _ hx).le.trans hu⟩
  have htgt (g : V) : ∃ u, g.val ∈ (e u).target ∧ (e u).symm g.val ∈ U := by
    obtain ⟨u, hu⟩ := g.property
    have hg : g.val ∈ (e u).target := by rw [ha]; exact hu.trans_lt htR
    refine ⟨u, hg, u, ?_⟩
    rw [← hn u _ ((e u).map_target hg), (e u).right_inv hg]
    exact hu
  have uniq {X : Space G} {g g' : rationalPoints G}
      (hg : IsLieExponential G X g) (hg' : IsLieExponential G X g') : g = g' :=
    rational_injective hgen ((hg n ρ).unique (hg' n ρ))
  have hlim (u : (Mat n F)ˣ) (X : Space G) (hX : X ∈ (e u).source) :
      Tendsto (fun m : ℕ => ((residueChar F : F) ^ m)⁻¹ •
        (r (e u X) ^ (residueChar F ^ m) - 1)) atTop (𝓝 (d X)) :=
    scaled_limit hR hR1.le hb hp u (d X) (r (e u X)) (by rw [hs] at hX; exact hX)
      (he u X hX).2
  have hback (u v : (Mat n F)ˣ) (X Y : Space G) (hx : X ∈ (e u).source)
      (hy : Y ∈ (e v).source) (h : e u X = e v Y) : X = Y := by
    have h₁ := hlim u X hx
    rw [h] at h₁
    exact kernelDifferential_injective ρ hρ.mono_overHom
      (tendsto_nhds_unique h₁ (hlim v Y hy))
  obtain ⟨E, hE⟩ := glue e U V hsrc htgt
    (fun u v X hx hy => uniq (he u X hx).1 (he v X hy).1) hback
  have hgraph (X : U) : IsLieExponential G X.val (E X).val := by
    obtain ⟨u, hu, h⟩ := hE X
    rw [h]
    exact (he u _ hu).1
  refine ⟨⟨rfl, U, V, hU, hV, hz, E, hgraph, ?_, hi, ?_⟩⟩
  · obtain ⟨u, hu, h⟩ := hE ⟨0, hz⟩
    rw [h]
    apply eq_one_of_matrix_eq_exp_zero (ρ := changeRep ρ u) (generates ρ hgen u)
    rw [changed_rational, changed_diff]
    exact (he u _ hu).2
  · intro g X
    have h := (exponentialNaturality F G).2 g⁻¹ X.val |>.2 _ (hgraph X)
    rw [inv_inv] at h
    have hh := uniq h (hgraph ⟨g⁻¹ • X.val, hi g X⟩)
    change g⁻¹ * (E X).val * (g ≫ 𝟙 G.X) = _
    rw [Category.comp_id]
    exact hh

end Langlands.Endoscopy.Transfer.Exponential
