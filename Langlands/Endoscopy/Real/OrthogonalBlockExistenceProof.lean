import Langlands.Endoscopy.Real.OrthogonalBlockExistenceStatement
import Langlands.Endoscopy.Real.OrthogonalBlockCentralizerProof

/-! # Orthogonal blocks from a finite isometry centralizer -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Parameter

universe u v

namespace OrthogonalDecomposition

variable {Γ : Type u} [Group Γ]

private theorem basis_action {V : Type v} [AddCommGroup V] [Module ℂ V] {d : ℕ}
    (b : Module.Basis (Fin d) ℂ V) (r : Γ →* ComplexGL d) (γ : Γ) (x : V) :
    b.equivFun ((Matrix.GeneralLinearGroup.toLin' b (r γ)).val x) =
      columnRep r γ (b.equivFun x) :=
  b.equivFun.apply_symm_apply _

/-- Write the action on a simple group algebra module in coordinates. -/
private theorem simple_block (Γ : Type u) [Group Γ] (V : Type v) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] [Module (MonoidAlgebra ℂ Γ) V]
    [IsScalarTower ℂ (MonoidAlgebra ℂ Γ) V] [IsSimpleModule (MonoidAlgebra ℂ Γ) V] :
    ∃ (d : ℕ) (r : Γ →* ComplexGL d) (c : V ≃ₗ[ℂ] (Fin d → ℂ)),
      0 < d ∧ (columnRep r).IsIrreducible ∧
      ∀ γ x, c (MonoidAlgebra.of ℂ Γ γ • x) = columnRep r γ (c x) := by
  let b := Module.finBasis ℂ V
  let R := Representation.ofModule' (k := ℂ) (G := Γ) V
  let r := (Matrix.GeneralLinearGroup.toLin' b).symm.toMonoidHom.comp R.asGroupHom
  have h (γ : Γ) (x : V) :
      b.equivFun (MonoidAlgebra.of ℂ Γ γ • x) = columnRep r γ (b.equivFun x) := by
    rw [← basis_action]
    have hγ : Matrix.GeneralLinearGroup.toLin' b (r γ) = R.asGroupHom γ :=
      (Matrix.GeneralLinearGroup.toLin' b).apply_symm_apply _
    rw [hγ, Representation.asGroupHom_apply]
    rfl
  have := IsSimpleModule.nontrivial (MonoidAlgebra ℂ Γ) V
  refine ⟨_, r, b.equivFun, Module.finrank_pos, ?_, h⟩
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  let e := b.equivFun.trans (columnRep r).asModuleEquiv.symm
  let f : V →ₗ[MonoidAlgebra ℂ Γ] (columnRep r).asModule :=
    MonoidAlgebra.equivariantOfLinearOfComm e.toLinearMap (fun γ x => by
      change (columnRep r).asModuleEquiv.symm (b.equivFun (MonoidAlgebra.of ℂ Γ γ • x)) = _
      rw [h]
      exact (columnRep r).asModuleEquiv_symm_map_rho γ _)
  exact (LinearEquiv.ofBijective f e.bijective).isSimpleModule_iff.mp inferInstance

/-- The finite direct sum of simple modules gives a product of column spaces. -/
private theorem decompose {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (R : Representation ℂ Γ V) (hs : R.IsSemisimpleRepresentation) :
    ∃ (n : ℕ) (d : Fin n → ℕ) (r : ∀ i, Γ →* ComplexGL (d i))
      (c : V ≃ₗ[ℂ] (∀ i, Fin (d i) → ℂ)),
      (∀ i, 0 < d i) ∧ (∀ i, (columnRep (r i)).IsIrreducible) ∧
      ∀ γ x i, c (R γ x) i = columnRep (r i) γ (c x i) := by
  have : IsSemisimpleModule (MonoidAlgebra ℂ Γ) R.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule R).mp hs
  have : Module.Finite (MonoidAlgebra ℂ Γ) R.asModule :=
    Module.Finite.of_restrictScalars_finite ℂ _ _
  obtain ⟨n, S, e, hS⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp (MonoidAlgebra ℂ Γ) R.asModule
  have hfin (i : Fin n) : FiniteDimensional ℂ (S i) :=
    Module.Finite.of_injective ((S i).subtype.restrictScalars ℂ) (S i).injective_subtype
  choose d r c hc using fun i => simple_block Γ (S i)
  let f : R.asModule ≃ₗ[MonoidAlgebra ℂ Γ] (∀ i, S i) :=
    e.trans DFinsupp.linearEquivFunOnFintype
  refine ⟨n, d, r, R.asModuleEquiv.symm.trans ((f.restrictScalars ℂ).trans
    (LinearEquiv.piCongrRight c)), fun i => (hc i).1, fun i => (hc i).2.1, ?_⟩
  intro γ x i
  change c i (f (R.asModuleEquiv.symm (R γ x)) i) = _
  rw [R.asModuleEquiv_symm_map_rho, map_smul, Pi.smul_apply, (hc i).2.2]
  rfl

variable {m : ℕ} {ρ : Γ →* full m (1 : ℂˣ)}

private theorem model_action (ρ : Γ →* full m (1 : ℂˣ)) (γ : Γ) (x : Space m ℂ) :
    (orthogonalBasis m).equivFun ((ρ γ).val x) =
      columnRep ((orthogonalGL m).comp ρ) γ ((orthogonalBasis m).equivFun x) := by
  rw [← basis_action]
  let e := (Matrix.GeneralLinearGroup.toLin' (orthogonalBasis m)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Space m ℂ))
  change _ = (orthogonalBasis m).equivFun (e (e.symm (ρ γ).val) x)
  rw [e.apply_symm_apply]

/-- Turn finiteness in the special group into a test for all equivariant operators. -/
private theorem selfadjoint (hf : Finite (specialParameterCentralizer ρ))
    (T : Space m ℂ →ₗ[ℂ] Space m ℂ) (hc : ∀ γ x, T ((ρ γ).val x) = (ρ γ).val (T x)) :
    ∀ x y, form m (1 : ℂˣ) (T x) y = form m (1 : ℂˣ) x (T y) := by
  have h := ((evenParameterCentralizer ρ).2.2.2 hf).1
  apply finiteIsometryCentralizer.selfadjoint _ (form_nondegenerate m (1 : ℂˣ)) (Set.range ρ) h T
  rintro _ ⟨γ, rfl⟩ x
  exact hc γ x

variable {n : ℕ} {d : Fin n → ℕ} {r : ∀ i, Γ →* ComplexGL (d i)}
  (c : Space m ℂ ≃ₗ[ℂ] (∀ i, Fin (d i) → ℂ))
  (hc : ∀ γ x i, c ((ρ γ).val x) i = columnRep (r i) γ (c x i))
  (hf : Finite (specialParameterCentralizer ρ))

private def incl (i : Fin n) : (Fin (d i) → ℂ) →ₗ[ℂ] Space m ℂ :=
  c.symm.toLinearMap ∘ₗ LinearMap.single ℂ (fun j => Fin (d j) → ℂ) i

private theorem coord_incl (i : Fin n) (x : Fin (d i) → ℂ) :
    c (incl c i x) = Pi.single i x := c.apply_symm_apply _

include hc in
private theorem incl_action (i : Fin n) (γ : Γ) (x : Fin (d i) → ℂ) :
    incl c i (columnRep (r i) γ x) = (ρ γ).val (incl c i x) := by
  apply c.injective
  funext j
  rw [hc, coord_incl, coord_incl]
  by_cases h : j = i
  · subst j
    simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

include hc hf

/-- Extend a single intertwiner by zero on the other coordinates. -/
private theorem entry {i j : Fin n} (f : (Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d j) → ℂ))
    (h : ∀ γ x, f (columnRep (r i) γ x) = columnRep (r j) γ (f x)) (x y : Space m ℂ) :
    form m (1 : ℂˣ) (incl c j (f (c x i))) y = form m (1 : ℂˣ) x (incl c j (f (c y i))) := by
  let T := incl c j ∘ₗ f ∘ₗ LinearMap.proj i ∘ₗ c.toLinearMap
  refine selfadjoint hf T ?_ x y
  intro γ z
  change incl c j (f (c ((ρ γ).val z) i)) = (ρ γ).val (incl c j (f (c z i)))
  rw [hc, h, incl_action c hc]

/-- The projection is self-adjoint, so pairing with the block already detects
all vectors in that block. -/
private theorem nondegenerate (i : Fin n) (x : Fin (d i) → ℂ)
    (h : ∀ y, form m (1 : ℂˣ) (incl c i x) (incl c i y) = 0) : x = 0 := by
  have hz : incl c i x = 0 := by
    apply form_nondegenerate m (1 : ℂˣ)
    intro y
    have he := entry c hc hf (i := i) (j := i) LinearMap.id (fun _ _ => rfl) (incl c i x) y
    rw [coord_incl, Pi.single_eq_same, LinearMap.id_apply, LinearMap.id_apply] at he
    exact he.trans (h _)
  have he := congrFun (congrArg c hz) i
  rwa [coord_incl, Pi.single_eq_same, map_zero, Pi.zero_apply] at he

/-- An intertwiner between distinct coordinates has zero pairing with its target. -/
private theorem distinct (pos : ∀ i, 0 < d i) (i j : Fin n) (hij : i ≠ j) :
    IsEmpty ((columnRep (r i)).Equiv (columnRep (r j))) := by
  constructor
  intro e
  have hz : e.toLinearEquiv 1 = 0 := by
    apply nondegenerate c hc hf j
    intro y
    have he := entry c hc hf (i := i) (j := j) e.toLinearMap e.toIntertwiningMap.isIntertwining
      (incl c i 1) (incl c j y)
    rw [coord_incl, Pi.single_eq_same, coord_incl, Pi.single_eq_of_ne hij, map_zero, map_zero,
      EpsilonHermitianForm.map_zero_right] at he
    exact he
  have h := e.toLinearEquiv.injective (hz.trans (map_zero e.toLinearEquiv).symm)
  exact one_ne_zero (congrFun h ⟨0, pos i⟩)

/-- Pull the model form back to the coordinate space of each summand. -/
private theorem parity (i : Fin n) : HasParity (.untwisted Γ) (r i) 1 := by
  let B := form m (1 : ℂˣ)
  let L : LinearMap.BilinForm ℂ (Space m ℂ) :=
    LinearMap.mk₂ ℂ B B.map_add_left B.map_smul_left B.map_add_right (fun a x y => by
      change B x (a • y) = a * B x y
      rw [B.map_smul_right, mul_comm]
      rfl)
  let b := L.comp (incl c i) (incl c i)
  have symm (x y) : b x y = b y x := by
    simpa only [Units.val_one, Int.cast_one, one_mul] using!
      B.conj_swap (incl c i y) (incl c i x)
  refine ⟨Or.inl rfl, b, ⟨⟨nondegenerate c hc hf i, ?_⟩, ?_⟩, ?_⟩
  · intro y hy
    exact nondegenerate c hc hf i y fun x => (symm y x).trans (hy x)
  · intro γ x y
    change B (incl c i (columnRep (r i) γ x)) (incl c i (columnRep (r i) γ y)) =
      B (incl c i x) (incl c i y)
    rw [incl_action c hc, incl_action c hc]
    exact (ρ γ).property _ _
  · intro x y
    simpa [ConjugationData.untwisted] using symm x y

end OrthogonalDecomposition

open OrthogonalDecomposition in
/-- For a completely reducible standard image, the special centralizer is finite
exactly when the image splits into distinct irreducible orthogonal blocks. -/
theorem orthogonalBlockExistence : OrthogonalBlockExistenceStatement.{u} := by
  intro Γ _ m ρ hs
  constructor
  · intro hf
    obtain ⟨n, d, r, f, pos, irr, h⟩ := decompose _ hs
    let c := (orthogonalBasis m).equivFun.trans f
    have hc (γ : Γ) (x : Space m ℂ) (i : Fin n) :
        c ((ρ γ).val x) i = columnRep (r i) γ (c x i) := by
      simp only [c, LinearEquiv.trans_apply, model_action, h]
    exact ⟨n, ⟨⟨d, pos, r, irr, distinct c hc hf pos, parity c hc hf, c, hc⟩⟩⟩
  · rintro ⟨n, ⟨D⟩⟩
    exact (orthogonalBlockCentralizer ρ D).2.2.2.1

end Langlands.Endoscopy.Real
