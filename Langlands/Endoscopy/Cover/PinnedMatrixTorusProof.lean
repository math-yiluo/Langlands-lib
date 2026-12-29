import Langlands.Endoscopy.Cover.PinnedMatrixTorus
import Langlands.Endoscopy.Cover.PinnedDualGroupLSplitting
import Langlands.Endoscopy.Cover.PinnedDualContinuity
import Langlands.Endoscopy.Cover.PinnedDualCentralizer
import Langlands.Endoscopy.Cover.PinnedTorusCentralRoots
import Langlands.Endoscopy.Cover.EndoscopicPairProof

/-! # Recovering torus coordinates from the representation and detecting the centre -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open Generic Parameter LocalDuality

universe u v

namespace PinnedMatrixTorus

section

variable {Y W : Type u} [AddCommGroup Y] [Group W] {n : ℕ}
  (ρ : Representation ℤ W Y) (j : DualPoints Y →* ComplexGL n)
  (hj : Function.Injective j) (Q : ComplexGL n) (χ : Fin n → Y)
  (hd : ∀ t, (Q * j t * Q⁻¹).val = Matrix.diagonal (fun i => (t (ofAdd (χ i)) : ℂ)))

include hj hd in
private lemma all_weights (S : AddSubgroup Y) (hs : ∀ i, χ i ∈ S) (y : Y) : y ∈ S := by
  by_contra hy
  have hq : (QuotientAddGroup.mk y : Y ⧸ S) ≠ 0 := by
    rwa [Ne, QuotientAddGroup.eq_zero_iff]
  obtain ⟨ψ, hψ⟩ := exists_dualPoint_ne_one hq
  let t := ψ.comp (QuotientAddGroup.mk' S).toMultiplicative
  have ht (i) : t (ofAdd (χ i)) = 1 := by
    change ψ (ofAdd (QuotientAddGroup.mk (χ i) : Y ⧸ S)) = 1
    rw [(QuotientAddGroup.eq_zero_iff _).mpr (hs i), ofAdd_zero, map_one]
  have h1 : t = 1 := by
    apply hj
    apply mul_left_cancel (a := Q)
    apply mul_right_cancel (b := Q⁻¹)
    apply Units.ext
    rw [hd, hd]
    simp only [ht, MonoidHom.one_apply]
  apply hψ
  change t (ofAdd y) = 1
  rw [h1, MonoidHom.one_apply]

include hj hd in
private lemma continuous_of_matrix {X : Type*} [TopologicalSpace X] (a : X → AnalyticDual ρ)
    (hc : Continuous (fun x => j (AnalyticDual.character ρ (a x)))) : Continuous a := by
  let t := fun x => AnalyticDual.character ρ (a x)
  let S : AddSubgroup Y := {
    carrier := {y | Continuous fun x => t x (ofAdd y)}
    zero_mem' := by simp only [Set.mem_ofPred_eq, ofAdd_zero, map_one, continuous_const]
    add_mem' := by
      intro y z hy hz
      simp only [Set.mem_ofPred_eq, ofAdd_add, map_mul] at *
      exact hy.mul hz
    neg_mem' := by
      intro y hy
      simp only [Set.mem_ofPred_eq, ofAdd_neg, map_inv] at *
      exact hy.inv }
  have hs (i) : χ i ∈ S := by
    have h : Continuous (fun x => Q * j (t x) * Q⁻¹) :=
      (continuous_const.mul hc).mul continuous_const
    change Continuous (fun x => t x (ofAdd (χ i)))
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    have h' := (Units.continuous_val.comp h).matrix_elem i i
    simpa only [Function.comp_def, hd, Matrix.diagonal_apply_eq] using h'
  apply (continuous_induced_rng (f := AnalyticDual.coordinates ρ)).mpr
  exact continuous_pi fun y => all_weights j hj Q χ hd S hs y

include hj hd in
private lemma embedding (hc : Continuous (fun a => j (AnalyticDual.character ρ a))) :
    Topology.IsEmbedding (fun a => j (AnalyticDual.character ρ a)) := by
  let m := fun a => j (AnalyticDual.character ρ a)
  let E := Equiv.ofInjective m (hj.comp (AnalyticDual.character ρ).injective)
  have h : Continuous (fun x => m (E.symm x)) := by
    have h' : (fun x => m (E.symm x)) = Subtype.val :=
      funext fun x => congrArg Subtype.val (E.apply_symm_apply x)
    rw [h']
    exact continuous_subtype_val
  let e : AnalyticDual ρ ≃ₜ Set.range m := {
    toEquiv := E
    continuous_toFun := hc.subtype_mk _
    continuous_invFun := continuous_of_matrix ρ j hj Q χ hd E.symm h }
  exact Topology.IsEmbedding.subtypeVal.comp e.isEmbedding

end

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v} {P : SplitPairing F K T I}
  {b : P.Base} {W : Type u} [Group W] {B : MatrixLGroup W} (D : PinnedDualGroup P b B)
  {N : Type u} [AddCommGroup N] {τ : Representation ℤ W N}
  {ρ : Representation ℤ W (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))}
  (f : τ.IntertwiningMap ρ) (e : Module.Basis b.support ℤ N)
  (hf : ∀ i : b.support, f (e i) = P.coroot i)
  (hj : ∀ a, D.torusEmbedding a ∈ B.dual)

private lemma commute_iff (a) :
    matrixTorus B hj a ∈ Subgroup.center B.dual ↔
      ∀ x : rationalPoints D.group,
        Commute (rationalPoints.map D.pinning.inclusion (D.torusPoint a)) x := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hc x
    apply D.matrix_injective
    rw [map_mul, map_mul]
    exact congrArg Subtype.val (hc ⟨D.matrix x, D.matrix_mem_group x⟩).symm
  · intro hc g
    have hg : g.val ∈ D.matrix.range := by
      rw [← show B.dual = D.matrix.range from D.dual_eq]
      exact g.property
    obtain ⟨x, hx⟩ := hg
    apply Subtype.ext
    change g.val * D.torusEmbedding a = D.torusEmbedding a * g.val
    rw [← hx]
    exact ((hc x).map D.matrix).eq.symm

private lemma root_eval (a) (i : D.pinning.rootIndex) :
    characterValues (D.torusPoint a) (ofAdd (D.pinning.rootDatum.root i)) =
      (a (ofAdd (P.coroot (D.datum.indexEquiv i))) : ℂ) := by
  have h : D.datum.weightMap (D.pinning.rootDatum.root i) =
      P.coroot (D.datum.indexEquiv i) := congrFun D.datum.root_weightMap i
  rw [D.characterValues_torusPoint, h]

include hf in
private lemma central_iff (a) :
    matrixTorus B hj a ∈ Subgroup.center B.dual ↔ adjointMap f a = 1 := by
  rw [commute_iff]
  constructor
  · intro h
    apply EndoscopicPair.basis_ext e
    intro i
    have ht := D.pinning.characterValues_root_eq_one_of_commute (D.torusPoint a) h
      _ (D.mem_pinning_base i.property)
    rw [root_eval, Equiv.apply_symm_apply] at ht
    change a (ofAdd (f (e i))) = 1
    rw [hf]
    exact Units.ext ht
  · intro h
    apply D.pinning.commute_of_simpleRoot_characterValues_eq_one
    intro i hi
    let k : b.support := ⟨D.datum.indexEquiv i, (D.mem_base_iff i).mp hi⟩
    have hk : a (ofAdd (f (e k))) = 1 := DFunLike.congr_fun h (ofAdd (e k))
    rw [hf] at hk
    rw [root_eval]
    exact congrArg Units.val hk

include hf in
private lemma center (g : B.dual) :
    g ∈ Subgroup.center B.dual ↔ ∃ a, adjointMap f a = 1 ∧ matrixTorus B hj a = g := by
  constructor
  · intro h
    have hc (a) : g.val * D.torusEmbedding a = D.torusEmbedding a * g.val :=
      congrArg Subtype.val ((Subgroup.mem_center_iff.mp h) (matrixTorus B hj a)).symm
    obtain ⟨a, ha⟩ := PinnedDualGroup.centralizer F K T I P b W B D g.val g.property hc
    have he : matrixTorus B hj a = g := Subtype.ext ha
    exact ⟨a, (central_iff D f e hf hj a).mp (he.symm ▸ h), he⟩
  · rintro ⟨a, ha, rfl⟩
    exact (central_iff D f e hf hj a).mpr ha

end PinnedMatrixTorus

theorem pinnedMatrixTorus : PinnedMatrixTorusStatement.{u,v} := by
  intro F K _ _ _ T I P b W _ B D N _ τ ρ f e hf
  have hj : ∀ a, D.torusEmbedding a ∈ B.dual := fun a =>
    D.matrix_mem_group (rationalPoints.map D.pinning.inclusion (D.torusPoint a))
  refine ⟨hj, ?_, PinnedMatrixTorus.center D f e hf hj, ?_⟩
  · obtain ⟨Q, χ, hQ⟩ := D.exists_diagonal_torusEmbedding
    apply (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ B.dual)).of_comp_iff.mp
    exact PinnedMatrixTorus.embedding ρ D.torusEmbedding D.torusEmbedding_injective Q
      (fun i => D.datum.weightMap (χ i)) hQ (PinnedDualGroup.continuity F K T I P b W B D)
  · intro a i r
    rw [hf]
    exact (D.isDualRootHom i.property).2 a (ofAdd r)

end Langlands.Endoscopy.Cover
