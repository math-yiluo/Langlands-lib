import Langlands.Stabilization.Descent.EllipticParameters
import Langlands.Stabilization.Coefficient.DeltaProof
import Langlands.Weil.CommutingSemisimplicityStatement

/-! # Finiteness via joint eigenvalues and fixed-centre indices -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.Data Endoscopy.Parameter
open scoped Pointwise

namespace EllipticParameters

variable {I : Type*}

private theorem pattern {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : I → Module.End ℂ V) (hc : ∀ i j, Commute (f i) (f j))
    (hs : ∀ i, (f i).IsSemisimple) :
    ∃ (s : Set V) (r : I → Set (s × s)), (Set.range r).Finite ∧
      ∀ i j, r i = r j → ∀ g : Module.End ℂ V, Commute (f i) g ↔ Commute (f j) g := by
  classical
  let S := {v : V | ∃ χ : I → ℂ, ∀ i, f i v = χ i • v}
  have hS : Submodule.span ℂ S = ⊤ := by
    apply top_unique
    rw [← joint_eigenspaces_span f hc hs]
    refine iSup_le fun χ v hv => Submodule.subset_span ?_
    exact ⟨χ, fun i => Module.End.mem_eigenspace_iff.mp
      ((iInf_le (fun j => (f j).eigenspace (χ j)) i) hv)⟩
  obtain ⟨s, hsub, hspan, hli⟩ := exists_linearIndependent ℂ S
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : s → V)) := by
    rw [Subtype.range_coe, hspan, hS]
  let b := Module.Basis.mk hli htop
  have hb (k : s) : b k ∈ S := by
    rw [show b k = k.val from Module.Basis.mk_apply hli htop k]
    exact hsub k.property
  choose χ hχ using (show ∀ k : s, ∃ χ : I → ℂ, ∀ i, f i (b k) = χ i • b k from hb)
  let : Finite s := hli.finite
  let := Fintype.ofFinite s
  have hd (i : I) : LinearMap.toMatrix b b (f i) = Matrix.diagonal (fun k => χ k i) := by
    ext k l
    rw [LinearMap.toMatrix_apply, hχ, map_smul, Module.Basis.repr_self]
    by_cases h : k = l
    · subst k
      simp
    · simp [h]
  let P (i : I) : Set (s × s) := {p | χ p.1 i = χ p.2 i}
  have criterion (i : I) (g : Module.End ℂ V) : Commute (f i) g ↔
      ∀ k l, (k, l) ∈ P i ∨ LinearMap.toMatrix b b g k l = 0 := by
    change f i * g = g * f i ↔ _
    rw [← (LinearMap.toMatrix b b).injective.eq_iff, LinearMap.toMatrix_mul,
      LinearMap.toMatrix_mul, hd, ← Matrix.ext_iff]
    refine forall_congr' fun k => forall_congr' fun l => ?_
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm _ (χ l i)]
    exact mul_eq_mul_right_iff
  refine ⟨s, P, Set.toFinite _, ?_⟩
  intro i j hij g
  rw [criterion i, criterion j, hij]

variable {W : Type*} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (D : I → EndoscopicDatum L a)

private theorem commute_iff {n : ℕ} (s x : ComplexGL n) :
    s * x = x * s ↔ Commute (Matrix.toLin' s.val) (Matrix.toLin' x.val) := by
  rw [← Units.val_injective.eq_iff, ← Matrix.toLin'.injective.eq_iff, Units.val_mul,
    Units.val_mul, Matrix.toLin'_mul, Matrix.toLin'_mul]
  rfl

private theorem finite_duals (hc : ∀ i j, Commute (D i).s (D j).s) :
    (Set.range fun i => (D i).dual).Finite := by
  obtain ⟨s, r, hr, h⟩ := pattern (fun i => Matrix.toLin' (D i).s.val)
    (fun i j => (commute_iff _ _).mp (hc i j)) (fun i => (D i).semisimple)
  have key (i j : I) (hij : r i = r j) : (D i).dual = (D j).dual := by
    have he : {x | x ∈ L.dual ∧ (D i).s * x = x * (D i).s} =
        {x | x ∈ L.dual ∧ (D j).s * x = x * (D j).s} := by
      ext x
      simp only [Set.mem_ofPred_eq, commute_iff, h i j hij]
    exact SetLike.coe_injective ((D i).dual_eq.trans
      ((congrArg (fun s => connectedComponentIn s 1) he).trans (D j).dual_eq.symm))
  let p := fun i => (D i).dual
  choose t ht using (show ∀ y : Set.range p, ∃ i, p i = y.val from fun y => y.property)
  let : Finite (Set.range r) := hr
  apply Finite.of_injective (fun y : Set.range p => Set.rangeFactorization r (t y))
  intro y z hyz
  exact Subtype.ext ((ht y).symm.trans ((key _ _ (congrArg Subtype.val hyz)).trans (ht z)))

private def C (d : EndoscopicDatum L a) : Subgroup (ComplexGL L.n) :=
  (Subgroup.centralizer (d.group : Set _)).comap (MonoidHom.inl _ W)

private theorem finite_centralizer {F : Type} [Field F] [NumberField F]
    {d : EndoscopicDatum L a} (A : GlobalData F d) (h : barredAutOrder d ≠ 0) :
    (fixedG L).relIndex (d.aut ⊓ C d) ≠ 0 := by
  have hz : fixedG L ≤ C d := fun _ hx => Delta.fixedG_centralizes_group d hx
  have hn : d.dual ≤ Subgroup.normalizer (fixedG L : Set _) := by
    apply le_trans _ (Subgroup.centralizer_le_normalizer _)
    intro x hx
    exact Subgroup.mem_centralizer_iff.mpr fun z hZ =>
      (Subgroup.mem_centralizer_iff.mp (Delta.fixedG_le_center L hZ).2 x (d.dual_le hx)).symm
  have he : (d.dual ⊔ fixedG L) ⊓ C d = fixedH d ⊔ fixedG L := by
    change _ = (d.dual ⊓ C d) ⊔ fixedG L
    rw [inf_comm, inf_comm d.dual]
    apply SetLike.coe_injective
    rw [Subgroup.coe_inf, Subgroup.coe_mul_of_left_le_normalizer_right _ _ hn,
      Subgroup.coe_mul_of_left_le_normalizer_right _ _ (inf_le_right.trans hn),
      Subgroup.inf_mul_assoc _ _ _ hz]
  have hi := Subgroup.relIndex_inter_ne_zero
    (show (d.dual ⊔ fixedG L).relIndex d.aut ≠ 0 from h) (C d)
  rw [he] at hi
  apply Subgroup.relIndex_ne_zero_trans _ hi
  have hn' : fixedH d ≤ Subgroup.normalizer (fixedG L : Set _) := inf_le_left.trans hn
  let := Subgroup.normal_subgroupOf_of_le_normalizer hn'
  let := Subgroup.normal_subgroupOf_sup_of_le_normalizer hn'
  have hr : (fixedG L).relIndex (fixedH d ⊔ fixedG L) = barredCentreOrder d :=
    Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient _ _ hn').toEquiv.symm
  rw [hr]
  exact (deltaFacts A).2.2.2.2.2.1.ne'

private theorem ratio {d e : EndoscopicDatum L a} (he : e.dual = d.dual)
    (hc : Commute d.s e.s)
    (hl : ∀ w : W, ∃ x ∈ d.group, x.2 = w ∧ Commute x.1 (e.s * d.s⁻¹)) :
    e.s * d.s⁻¹ ∈ d.aut ⊓ C d := by
  let r := e.s * d.s⁻¹
  have hC : r ∈ C d := by
    refine Subgroup.mem_centralizer_iff.mpr fun y hy => ?_
    obtain ⟨x, hx, hw, hxr⟩ := hl y.2
    have hz : y.1 * x.1⁻¹ ∈ d.dual := by
      have hm := d.group.mul_mem hy (d.group.inv_mem hx)
      rw [show y * x⁻¹ = (y.1 * x.1⁻¹, 1) by ext <;> simp [hw]] at hm
      exact hm
    have hd : Commute (y.1 * x.1⁻¹) d.s := (d.commute_s_of_mem_dual hz).symm
    have he' : Commute (y.1 * x.1⁻¹) e.s :=
      (e.commute_s_of_mem_dual (he.symm ▸ hz)).symm
    have hy' : Commute y.1 r := by
      simpa only [inv_mul_cancel_right] using (he'.mul_right hd.inv_right).mul_left hxr
    exact Prod.ext hy'.eq (by simp)
  refine ⟨⟨?_, Subgroup.conjAct_pointwise_smul_eq_self
    (Subgroup.centralizer_le_normalizer _ hC), 1, (center _).one_mem, ?_⟩, hC⟩
  · have hr := L.dual.mul_mem e.s_mem (L.dual.inv_mem d.s_mem)
    simpa only [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] using hr
  · have h := (hc.mul_right (Commute.refl d.s).inv_right).symm.eq
    rw [h, mul_inv_cancel_right, one_mul]

end EllipticParameters

open EllipticParameters

/-- A commuting family has finitely many dual groups and finite elliptic
fibres under separation and compatibility of lifts. -/
theorem ellipticParameters : EllipticParametersStatement := by
  intro W _ _ L a I D hc
  have hd := finite_duals D hc
  refine ⟨hd, ?_⟩
  intro F _ _ A ha hl hs
  let p := fun i => (D i).dual
  apply Set.finite_univ_iff.mp
  refine Set.Finite.of_finite_fibers p (by rw [Set.image_univ]; exact hd) ?_
  rintro _ ⟨i, -, rfl⟩
  let S := Set.univ ∩ p ⁻¹' {p i}
  let H := (D i).aut ⊓ C (D i)
  let Z := (fixedG L).subgroupOf H
  have hZ : Nat.card (H ⧸ Z) ≠ 0 := finite_centralizer (A i) (ha i)
  let : Finite (H ⧸ Z) := Nat.finite_of_card_ne_zero hZ
  let r (j : S) : H := ⟨(D j.val).s * (D i).s⁻¹,
    ratio (d := D i) (e := D j.val) j.property.2 (hc i j.val) (hl i j.val)⟩
  apply Finite.of_injective (fun j : S => (↑(r j)⁻¹ : H ⧸ Z))
  intro j k h
  have h' := QuotientGroup.eq.mp h
  rw [inv_inv] at h'
  change ((D j.val).s * (D i).s⁻¹) * ((D k.val).s * (D i).s⁻¹)⁻¹ ∈ fixedG L at h'
  rw [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at h'
  exact Subtype.ext (hs k.val j.val h').symm

end Langlands.Stabilization.Descent
