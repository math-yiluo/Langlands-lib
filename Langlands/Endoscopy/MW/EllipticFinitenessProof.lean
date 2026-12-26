import Langlands.Endoscopy.MW.EllipticFiniteness
import Langlands.Endoscopy.Data.OutProof
import Langlands.Group.InternalPolarFactors
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.Analysis.CStarAlgebra.Fuglede
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Elliptic members of a central family of twisted parameters -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Generic Data
open Langlands.Group.AlgebraicMatrixPowers Langlands.Group.InternalPolarFactors
open Langlands.LinearLieGroup NormedSpace
open scoped Matrix Matrix.Norms.Operator _root_.Topology

universe u

section Matrices
variable {n : ℕ} {I : Type*}

/-- On a common eigenbasis, a centralizer is determined by the equivalence
relation recording which eigenvalues are equal. -/
private theorem finite_centralizers (s : I → ComplexGL n)
    (hc : ∀ i j, Commute (s i) (s j))
    (hs : ∀ i, Module.End.IsSemisimple (Matrix.toLin' (s i).val)) :
    (Set.range fun i => {g : ComplexGL n | s i * g = g * s i}).Finite := by
  classical
  let f (i : I) := Matrix.toLin' (s i).val
  have hcom : Pairwise fun i j => Commute (f i) (f j) := by
    intro i j _
    change Matrix.toLin' (s i).val * Matrix.toLin' (s j).val =
      Matrix.toLin' (s j).val * Matrix.toLin' (s i).val
    have e := congrArg (fun u : ComplexGL n => Matrix.toLin' u.val) (hc i j).eq
    simp only [Units.val_mul, Matrix.toLin'_mul] at e
    exact e
  let S : Set (Fin n → ℂ) := {v | ∃ χ : I → ℂ, ∀ i, f i v = χ i • v}
  have hS : ⊤ ≤ Submodule.span ℂ S := by
    rw [← Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      f hcom (fun i => Module.End.iSup_maxGenEigenspace_eq_top (f i))]
    refine iSup_le fun χ v hv => Submodule.subset_span ⟨χ, fun i => ?_⟩
    have hi : v ∈ Module.End.maxGenEigenspace (Matrix.toLin' (s i).val) (χ i) :=
      (iInf_le (fun i => Module.End.maxGenEigenspace (f i) (χ i)) i) hv
    rw [(hs i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hi
    exact Module.End.mem_eigenspace_iff.mp hi
  let J := (linearIndepOn_empty ℂ id).extend (Set.empty_subset S)
  let b : Module.Basis (↥J) ℂ (Fin n → ℂ) := Module.Basis.ofSpan hS
  have h (j) : b j ∈ S := Module.Basis.ofSpan_subset hS ⟨j, rfl⟩
  choose χ hχ using h
  let := Fintype.ofFinite (↥J)
  let A (g : ComplexGL n) := LinearMap.toMatrix b b (Matrix.toLin' g.val)
  have hdiag (i : I) : A (s i) = Matrix.diagonal (fun j => χ j i) := by
    ext j k
    change LinearMap.toMatrix b b (f i) j k = _
    rw [LinearMap.toMatrix_apply, hχ k i, map_smul, b.repr_self]
    by_cases h : j = k
    · subst k; simp
    · simp [h]
  have hmul (x y : ComplexGL n) : A (x * y) = A x * A y := by
    simp only [A, Units.val_mul, Matrix.toLin'_mul]
    exact LinearMap.toMatrix_comp b b b _ _
  have hi : Function.Injective A := fun _ _ h => Units.ext
    (Matrix.toLin'.injective ((LinearMap.toMatrix b b).injective h))
  let C (R : Set (↥J × ↥J)) := {g : ComplexGL n | ∀ j k, (j,k) ∈ R ∨ A g j k = 0}
  refine (Set.finite_range C).subset ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨{p | χ p.1 i = χ p.2 i}, ?_⟩
  ext g
  change (∀ j k, χ j i = χ k i ∨ A g j k = 0) ↔ s i * g = g * s i
  rw [← hi.eq_iff, hmul, hmul, hdiag, ← Matrix.ext_iff]
  refine forall_congr' fun j => forall_congr' fun k => ?_
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (A g j k),
    ← sub_eq_zero (a := χ j i * A g j k), ← sub_mul, mul_eq_zero, sub_eq_zero]

end Matrices

namespace EllipticFiniteness
open Data.OutKernel

section Components
variable {n : ℕ} {H J : Subgroup (ComplexGL n)}

private theorem poly_inf (hH : IsPolynomiallyDefined H) (hJ : IsPolynomiallyDefined J) :
    IsPolynomiallyDefined (H ⊓ J) := by
  obtain ⟨P, hp⟩ := hH
  obtain ⟨Q, hq⟩ := hJ
  refine ⟨P ∪ Q, fun g => ?_⟩
  rw [Subgroup.mem_inf, hp, hq, Set.forall_mem_union]

open scoped Matrix.Norms.L2Operator in
private theorem star_mem_centralizer {x : ComplexGL n} (hx : IsStarNormal x.val)
    {S : Set (ComplexGL n)} (h : x ∈ Subgroup.centralizer S) :
    star x ∈ Subgroup.centralizer S := by
  refine Subgroup.mem_centralizer_iff.mpr fun g hg => Units.ext ?_
  exact SemiconjBy.star_right hx hx (x := g.val)
    (congrArg Units.val (Subgroup.mem_centralizer_iff.mp h g hg))

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private theorem exp_mem_component (hH : IsClosed (H : Set (ComplexGL n)))
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieSubmodule H hH) :
    expUnit _ X ∈ connectedComponentIn (H : Set (ComplexGL n)) 1 := by
  let f : ℝ → ComplexGL n := fun t => expUnit _ (t • X)
  have hc : Continuous f := (continuous_expUnit _).comp (continuous_id.smul continuous_const)
  have h1 : 1 ∈ Set.range f := ⟨0, Units.ext (by change exp ((0 : ℝ) • X) = 1; simp)⟩
  apply (isPreconnected_range hc).subset_connectedComponentIn h1
  · exact Set.range_subset_iff.mpr (fun t => hX t)
  · exact ⟨1, by simp [f]⟩

/-- If the identity component lies in `J`, each coset has a unitary representative,
so the discrete quotient is compact. -/
private theorem finite_quotient (hp : IsPolynomiallyDefined H)
    (hH : IsClosed (H : Set (ComplexGL n))) (hs : ∀ x ∈ H, star x ∈ H)
    (hJ : connectedComponentIn (H : Set (ComplexGL n)) 1 ⊆ (J : Set (ComplexGL n))) :
    Finite (H ⧸ J.subgroupOf H) := by
  let : DiscreteTopology (H ⧸ J.subgroupOf H) := by
    apply QuotientGroup.discreteTopology
    apply Subgroup.isOpen_of_mem_nhds (g := 1)
    obtain ⟨V, ho, h1, hV⟩ := exists_nhds_one_subset_expUnit_image hH
    have hn := (ho.preimage (continuous_subtype_val (p := (· ∈ H)))).mem_nhds
      (show (1 : H).val ∈ V from h1)
    refine Filter.mem_of_superset hn ?_
    intro u hu
    obtain ⟨X, hX, hx⟩ := hV u.val hu u.property
    change u.val ∈ J
    rw [← hx]
    exact hJ (exp_mem_component hH hX)
  have hc : IsCompact (Subtype.val ⁻¹' (unitaryUnits n : Set (ComplexGL n)) : Set H) :=
    (_root_.Topology.IsClosedEmbedding.subtypeVal (p := (· ∈ H)) hH).isCompact_preimage
      isCompact_unitaryUnits
  let q : H → H ⧸ J.subgroupOf H := QuotientGroup.mk
  have hf : (q '' (Subtype.val ⁻¹' (unitaryUnits n : Set (ComplexGL n)) : Set H)).Finite :=
    isCompact_iff_finite.mp (hc.image QuotientGroup.continuous_mk)
  apply Set.finite_univ_iff.mp
  refine hf.subset ?_
  intro y _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨k, a, hk, ha, hku, hpos, he⟩ := exists_unitary_posDef_factors H hp hs g g.property
  refine ⟨⟨k, hk⟩, mem_unitaryUnits.mpr hku, QuotientGroup.eq.mpr ?_⟩
  change k⁻¹ * g.val ∈ J
  rw [he, inv_mul_cancel_left]
  apply hJ
  have hm := exp_mem_component hH (posLog_mem_lieSubmodule hp hH hpos ha)
  rwa [expUnit_posLog] at hm

end Components

variable {W : Type u} [Group W] {L : TwistedMatrixLGroup W} {M : DualSubgroup L}

private theorem joint_commute {x : ComplexGL L.n} (hx : x ∈ M.jointCenter)
    {s : ComplexGL L.n} (hs : s * L.twist⁻¹ ∈ M.model.dual) : Commute s x := by
  have h : Commute (s * L.twist⁻¹) x := Subgroup.mem_centralizer_iff.mp hx.1.1.2 _ hs
  have ht : Commute L.twist x := Subgroup.mem_centralizer_iff.mp hx.2 _ (Set.mem_singleton _)
  simpa only [inv_mul_cancel_right] using h.mul_left ht

variable [TopologicalSpace W] {a : W → ComplexGL L.n}

private def stabilizer (M : DualSubgroup L) (E : EndoscopicDatum L a) :
    Subgroup (ComplexGL L.n) :=
  M.jointCenter ⊓ Subgroup.centralizer (Prod.fst '' (E.group : Set (ComplexGL L.n × W)))

private theorem stabilizer_star (hM : M.model.toMatrixLGroup.IsReductiveModel)
    (E : EndoscopicDatum L a) : ∀ x ∈ stabilizer M E, star x ∈ stabilizer M E := by
  intro x hx
  obtain ⟨w, hw, e⟩ := hM.2 x hx.1.1.1.1
  have he : w = star x := Units.ext e
  have hn : IsStarNormal x.val := by
    constructor
    rw [Matrix.star_eq_conjTranspose, ← e]
    exact congrArg Units.val (Subgroup.mem_centralizer_iff.mp hx.1.1.1.2 w hw)
  exact ⟨⟨⟨⟨he ▸ hw, star_mem_centralizer hn hx.1.1.1.2⟩,
    star_mem_centralizer hn hx.1.1.2⟩, star_mem_centralizer hn hx.1.2⟩,
    star_mem_centralizer hn hx.2⟩

/-- The connected stabilizer lies in the endoscopic dual group and centralizes
its Weil extension. Ellipticity then puts it in the ambient center. -/
private theorem stabilizer_component (E : EndoscopicDatum L a)
    (hs : E.s * L.twist⁻¹ ∈ M.model.dual) (he : E.IsElliptic) :
    connectedComponentIn (stabilizer M E : Set (ComplexGL L.n)) 1 ⊆
      (center L.toMatrixLGroup : Set (ComplexGL L.n)) := by
  let S := (stabilizer M E : Set (ComplexGL L.n))
  have hsub : connectedComponentIn S 1 ⊆ (E.dual : Set (ComplexGL L.n)) := by
    change connectedComponentIn S 1 ⊆ {g | MonoidHom.inl (ComplexGL L.n) W g ∈ E.group}
    rw [E.dual_eq]
    exact connectedComponentIn_mono 1 fun x hx =>
      ⟨M.le hx.1.1.1.1, (joint_commute hx.1 hs).eq⟩
  apply Set.Subset.trans _ he
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (stabilizer M E).one_mem) ?_
  intro x hx
  have h : x ∈ stabilizer M E := connectedComponentIn_subset S 1 hx
  refine ⟨hsub hx, fun g hg => Prod.ext ?_ (show 1 * g.2 = g.2 * 1 by simp)⟩
  exact (Subgroup.mem_centralizer_iff.mp h.2 _ ⟨g, hg, rfl⟩).symm

private theorem finite_stabilizer (hM : M.model.toMatrixLGroup.IsReductiveModel)
    (E : EndoscopicDatum L a) (hs : E.s * L.twist⁻¹ ∈ M.model.dual) (he : E.IsElliptic) :
    Finite (stabilizer M E ⧸ (center L.toMatrixLGroup).subgroupOf (stabilizer M E)) := by
  apply finite_quotient _ _ (stabilizer_star hM E) (stabilizer_component E hs he)
  · exact poly_inf (poly_inf (poly_inf (poly_inf (isPolynomiallyDefined_dual hM.1)
      (isPolynomiallyDefined_centralizer _)) (isPolynomiallyDefined_centralizer _))
      (isPolynomiallyDefined_centralizer _)) (isPolynomiallyDefined_centralizer _)
  · exact ((((StandardOutKernel.isClosed_dual hM.1).inter (Set.isClosed_centralizer _)).inter
      (Set.isClosed_centralizer _)).inter (Set.isClosed_centralizer _)).inter
      (Set.isClosed_centralizer _)

private theorem denominator_commute (D : EndoscopicDatum M.model a)
    (x : M.jointCenter) (hx : x ∈ M.denominator) (g : ComplexGL L.n × W) (hg : g ∈ L.group) :
    Commute x.val g.1 := by
  obtain ⟨c, _, hc⟩ := D.split
  have hm := D.le (hc g.2).1
  have h : g.1 * (c g.2).1⁻¹ ∈ L.dual := by
    have hk := L.group.mul_mem hg (L.group.inv_mem (M.le hm))
    have he : g * (c g.2)⁻¹ = (g.1 * (c g.2).1⁻¹, (1 : W)) :=
      Prod.ext rfl (by simp [(hc g.2).2])
    rw [he] at hk
    exact hk
  have h₁ : Commute (g.1 * (c g.2).1⁻¹) x.val := Subgroup.mem_centralizer_iff.mp hx.2 _ h
  have h₂ : Commute (c g.2).1 x.val := Subgroup.mem_centralizer_iff.mp x.property.1.2 _
    ⟨_, hm, rfl⟩
  simpa only [inv_mul_cancel_right] using (h₁.mul_left h₂).symm

private theorem same_centralizer (D : EndoscopicDatum M.model a) (t : ComplexGL L.n)
    (ht : t * L.twist⁻¹ ∈ M.model.dual)
    (x y : M.jointCenter) (E F : EndoscopicDatum L a)
    (he : E.s = x.val * t) (hf : F.s = y.val * t)
    (hp : (E.group : Set _) = dualProduct L E.s D.group)
    (hc : {g | F.s * g = g * F.s} = {g | E.s * g = g * E.s}) :
    x.val⁻¹ * y.val ∈ stabilizer M E := by
  have h := M.jointCenter.mul_mem (M.jointCenter.inv_mem x.property) y.property
  have hd : x.val⁻¹ * y.val = E.s⁻¹ * F.s := by
    rw [eq_inv_mul_iff_mul_eq, he, hf, mul_assoc, (joint_commute h ht).eq,
      ← mul_assoc, mul_inv_cancel_left]
  refine ⟨h, Subgroup.mem_centralizer_iff.mpr ?_⟩
  rintro _ ⟨p, hmem, rfl⟩
  rw [hp] at hmem
  obtain ⟨g, hg, m, hm, rfl⟩ := hmem
  have hge : E.s * g = g * E.s := (connectedComponentIn_subset _ _ hg).2
  have hgf : F.s * g = g * F.s := by
    change g ∈ {g | F.s * g = g * F.s}
    rw [hc]
    exact hge
  have cg : Commute g (x.val⁻¹ * y.val) := by
    rw [hd]
    exact ((show Commute E.s g from hge).inv_left.mul_left hgf).symm
  have cm : Commute m.1 (x.val⁻¹ * y.val) :=
    Subgroup.mem_centralizer_iff.mp h.1.2 _ ⟨m, D.le hm, rfl⟩
  exact (cg.mul_left cm).eq

private theorem finite_classes (hM : M.model.toMatrixLGroup.IsReductiveModel)
    (D : EndoscopicDatum M.model a) (z : ComplexGL L.n) (hz : z ∈ center M.model.toMatrixLGroup) :
    (M.ellipticClasses D z).Finite := by
  classical
  let I := ↥(M.ellipticClasses D z)
  let t := z * D.s
  have ht : t * L.twist⁻¹ ∈ M.model.dual := by
    rw [show t = z * D.s from rfl, mul_assoc]
    exact M.model.dual.mul_mem hz.1 D.s_mem
  have hh (i : I) : ∃ (x : M.jointCenter) (E : EndoscopicDatum L a),
      QuotientGroup.mk x = i.val ∧ E.s = x.val * t ∧
      (E.group : Set _) = dualProduct L E.s D.group ∧ E.IsElliptic := by
    obtain ⟨x, E, hq, he, hp, hel⟩ := i.property
    exact ⟨x, E, hq, he.trans (mul_assoc _ _ _), hp, hel⟩
  choose x E hq he hp hel using hh
  have hs (i : I) : (E i).s * L.twist⁻¹ ∈ M.model.dual := by
    rw [he, mul_assoc]
    exact M.model.dual.mul_mem (x i).property.1.1.1 ht
  have hc (i j : I) : Commute (E i).s (E j).s := by
    rw [he j]
    have hm : Commute (E i).s t := by
      rw [he i]
      exact (joint_commute (x i).property ht).symm.mul_left (Commute.refl _)
    exact (joint_commute (x j).property (hs i)).mul_right hm
  let C (i : I) : Set (ComplexGL L.n) := {g | (E i).s * g = g * (E i).s}
  have hC : (Set.range C).Finite := finite_centralizers (fun i => (E i).s) hc
    (fun i => (E i).semisimple)
  let B (c : Set (ComplexGL L.n)) := {q | ∃ i : I, C i = c ∧ i.val = q}
  have hb (c) (hc : c ∈ Set.range C) : (B c).Finite := by
    obtain ⟨i, rfl⟩ := hc
    have := finite_stabilizer hM (E i) (hs i) (hel i)
    have hle : stabilizer M (E i) ≤ M.jointCenter := inf_le_left
    let f := Subgroup.quotientSubgroupOfEmbeddingOfLE (center L.toMatrixLGroup) hle
    refine (Set.finite_range (fun q => x i • f q)).subset ?_
    rintro _ ⟨j, hj, rfl⟩
    have h := same_centralizer D t ht (x i) (x j) (E i) (E j) (he i) (he j) (hp i) hj
    refine ⟨QuotientGroup.mk (⟨_, h⟩ : stabilizer M (E i)), ?_⟩
    change QuotientGroup.mk (x i * ((x i)⁻¹ * x j)) = j.val
    rw [mul_inv_cancel_left, hq]
  refine (hC.biUnion hb).subset ?_
  intro q h
  let i : I := ⟨q, h⟩
  exact Set.mem_iUnion₂.mpr ⟨C i, Set.mem_range_self i, i, rfl, rfl⟩

end EllipticFiniteness

open EllipticFiniteness

theorem ellipticFinitenessStatement : EllipticFinitenessStatement.{u} := by
  intro W _ _ L M hM a D
  exact ⟨denominator_commute D, finite_classes hM D⟩

end Langlands.Endoscopy.MW
