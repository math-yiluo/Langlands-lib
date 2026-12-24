import Langlands.Stabilization.Elliptic.AdelicTorusAssembly

/-! Projection of the adelic transfer to a completion. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Elliptic.TorusTransfer

open Global Global.AdelicFunctoriality GroupScheme Galois Endoscopy Endoscopy.LocalDuality
open ClassFieldTheory.Global

attribute [local instance] relativeIdeleAction relativeIdeleClassAction

variable (F : Type) [Field F] [NumberField F]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (E : Type) [Field E] [NumberField E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  (L : Type) [Field L] [Algebra F L] (p : Adeles F →ₐ[F] L)
  (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)

/-- Restrict the chosen embedding to the splitting field. -/
def embedding : E →ₐ[F] AlgebraicClosure L :=
  j.comp (IsScalarTower.toAlgHom F E (AlgebraicClosure F))

/-- The composite from the tensor description over the splitting field to the
algebraic closure of the completion. -/
def projectTensor : E ⊗[F] Adeles F →ₐ[F] AlgebraicClosure L :=
  (localProjection F L p j).comp (extendTensor F E)

omit [NumberField E] in
theorem projectTensor_tmul (a : E) (u : Adeles F) :
    projectTensor F E L p j (a ⊗ₜ[F] u) =
      embedding F E L j a * algebraMap L (AlgebraicClosure L) (p u) := by
  simp only [projectTensor, localProjection, extendTensor, AlgHom.comp_apply,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul]
  rfl

/-- The image of an idèle in local geometric points of the multiplicative group. -/
def projectUnit : Ideles E →* (AlgebraicClosure L)ˣ :=
  (Units.map (projectTensor F E L p j).toMonoidHom).comp (tensorUnit F E)

/-- Determine the projected idèle by checking a proposed coordinate map on the
splitting field and on the base adèles. -/
theorem projectUnit_val (ψ : Adeles E →+* AlgebraicClosure L)
    (hE : ∀ a, ψ (algebraMap E (Adeles E) a) = embedding F E L j a)
    (hF : ∀ u : Adeles F, ψ (adeleInclusion u) = algebraMap L (AlgebraicClosure L) (p u))
    (u : Ideles E) : (projectUnit F E L p j u).val = ψ u.val := by
  have h (t : E ⊗[F] Adeles F) :
      projectTensor F E L p j t = ψ (numberFieldAdeleTensorEquiv F E t) := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => rw [projectTensor_tmul, numberFieldAdeleTensorEquiv_tmul, map_mul, hE, hF]
    | add t t' ht ht' => rw [map_add, map_add, map_add, ht, ht']
  change projectTensor F E L p j ((numberFieldAdeleTensorEquiv F E).symm u.val) = _
  rw [h, AlgEquiv.apply_symm_apply]

/-- Evaluate an $E$-cocharacter using the chosen embedding into the local closure. -/
def atEmbedding (x : lattice F T E) : (AlgebraicClosure L)ˣ →* LocalPoints F L T :=
  let _ := (embedding F E L j).toRingHom.toAlgebra
  let _ := IsScalarTower.of_algHom (embedding F E L j)
  WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom x) (AlgebraicClosure L)

omit [NumberField E] in
private theorem projectTensor_algebraMap (a : E) :
    projectTensor F E L p j (algebraMap E (E ⊗[F] Adeles F) a) = embedding F E L j a := by
  change projectTensor F E L p j (a ⊗ₜ[F] (1 : Adeles F)) = _
  rw [projectTensor_tmul, map_one, map_one, mul_one]

omit [NumberField E] in
private theorem projectedEvaluation (x : lattice F T E) (u : (E ⊗[F] Adeles F)ˣ) :
    Lie.affineMap T.toGrp (projectTensor F E L p j)
      (WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom x) (E ⊗[F] Adeles F) u) =
    atEmbedding F T E L j x (Units.map (projectTensor F E L p j).toMonoidHom u) := by
  let _ := (embedding F E L j).toRingHom.toAlgebra
  let _ := IsScalarTower.of_algHom (embedding F E L j)
  let f : E ⊗[F] Adeles F →ₐ[E] AlgebraicClosure L :=
    { (projectTensor F E L p j).toRingHom with commutes' := projectTensor_algebraMap F E L p j }
  exact (WeilGm.cocharacterValue_naturality F E T (CommGroupScheme.groupHom x) f u).symm

theorem localPoint_evaluate (x : lattice F T E) (u : Ideles E) :
    localPoint F L T p j (evaluate F T E x u) =
      atEmbedding F T E L j x (projectUnit F E L p j u) := by
  rw [evaluate_apply]
  exact (Lie.affineMap_comp T.toGrp (extendTensor F E) (localProjection F L p j)
    (WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom x) (E ⊗[F] Adeles F)
      (tensorUnit F E u))).symm.trans (projectedEvaluation F T E L p j x (tensorUnit F E u))

theorem localPoint_evaluate_one (x : lattice F T E) (u : Ideles E)
    (hu : projectUnit F E L p j u = 1) : localPoint F L T p j (evaluate F T E x u) = 1 := by
  rw [localPoint_evaluate, hu, map_one]

/-- Restriction and projection of an adelic cochain. -/
def projected (b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp)
    (s : Gal(AlgebraicClosure L/L)) : LocalPoints F L T :=
  localPoint F L T p j (b (decompositionMonoidHom L j s))

theorem local_of_projected (b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp)
    (c : LocalTorusH1 F L T)
    (a : TwistedConjugacy.Cocycle Gal(AlgebraicClosure L/L) (LocalPoints F L T))
    (ha : IsLocallyConstant a.val) (hc : lcClass a ha = c)
    (he : ∀ s, projected F T L p j b s = a.val s) : IsLocalComponent F L T p j b c :=
  ⟨a, ha, hc, fun s => (he s).symm⟩

variable [IsGalois F E] {H : Type} [Group H] [Fintype H] {d : H →* Gal(E/F)}
  (R : Representatives d) [Fintype (Gal(E/F) ⧸ d.range)]
  (x : lattice F T E) (z : H × H → Ideles E)

local notation "ρ" => cocharacterLattice.galoisRepresentation F E T

/-- Away from the support of every translate, the local cocycle is trivial. -/
theorem adelicLift_away
    (hp : ∀ a : Gal(E/F), ∀ k l, projectUnit F E L p j (a • z (k, l)) = 1) :
    IsLocalComponent F L T p j (adelicLift F T E R x z) 1 := by
  apply local_one
  intro s
  exact R.project_away ρ x (evaluate F T E) z (localPoint F L T p j)
    (fun a w k l => localPoint_evaluate_one F T E L p j w _ (hp a k l))
    (AlgEquiv.restrictNormalHom E (decompositionMonoidHom L j s))

/-- Evaluate each cocharacter against the corresponding coefficient in a row
of the two-cochain and multiply the resulting points. -/
def rowProduct {X U M : Type} [CommMonoid M] (ev : X → U → M) (f : H → X)
    (u : H × H → U) (k : H) : M :=
  ∏ l : H, ev (f (k * l)) (u (k, l))

omit [NumberField F] [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
    [IsGalois F E] in
private theorem base_aux {A : Type} [CommRing A] [Algebra F A]
    (ev : lattice F T E → Ideles E →* Lie.AffinePoints T.toGrp A)
    (q : Lie.AffinePoints T.toGrp A →* LocalPoints F L T)
    {U : Type} (w : lattice F T E → U → LocalPoints F L T) (u : H × H → U)
    (he : ∀ t i, q (ev t (z i)) = w t (u i))
    (hp : ∀ a : Gal(E/F), a ∉ d.range → ∀ t k l, q (ev t (a • z (k, l))) = 1)
    (g : Gal(E/F)) (h : H) (hg : g = d h) :
    q (R.transfer ρ x ev z g) = rowProduct w (fun g => ρ (d g) x) u h := by
  subst g
  exact (R.project_base ρ x ev z q hp h).trans (Finset.prod_congr rfl fun _ _ => he _ _)

/-- The local product computed in the global cocharacter lattice. -/
def normProduct (d : H →* Gal(E/F)) (u : H × H → (AlgebraicClosure L)ˣ) (k : H) :
    LocalPoints F L T :=
  rowProduct (fun t a => atEmbedding F T E L j t a) (fun g => ρ (d g) x) u k

/-- At the chosen place, restriction of the adelic lift gives the local
norm-zero formula, inflated along `π`. -/
theorem adelicLift_base (π : Gal(AlgebraicClosure L/L) →* H)
    (hπ : ∀ s, AlgEquiv.restrictNormalHom E (decompositionMonoidHom L j s) = d (π s))
    (hp : ∀ a : Gal(E/F), a ∉ d.range → ∀ k l, projectUnit F E L p j (a • z (k, l)) = 1)
    (u : H × H → (AlgebraicClosure L)ˣ)
    (hu : ∀ i, projectUnit F E L p j (z i) = u i)
    (s : Gal(AlgebraicClosure L/L)) :
    projected F T L p j (adelicLift F T E R x z) s =
      normProduct F T E L j x d u (π s) := by
  exact base_aux F T E L R x z (evaluate F T E) (localPoint F L T p j)
    (fun t a => atEmbedding F T E L j t a) u
    (fun t i => (localPoint_evaluate F T E L p j t (z i)).trans
      (congrArg (atEmbedding F T E L j t) (hu i)))
    (fun a ha w k l => localPoint_evaluate_one F T E L p j w _ (hp a ha k l)) _ _ (hπ s)

end Langlands.Stabilization.Elliptic.TorusTransfer
