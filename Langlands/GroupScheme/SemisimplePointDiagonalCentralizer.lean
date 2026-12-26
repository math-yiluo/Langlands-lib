import Langlands.GroupScheme.Absolute.StronglyRegularTorusPointProof
import Langlands.GroupScheme.Torus.GenericPointCentralizerProof
import Langlands.GroupScheme.MatrixRepresentation.CharacterSpanEmbedding
import Langlands.GroupScheme.MatrixRepresentation.RationalDualConjugateIrreducibility
import Langlands.GroupScheme.SubgroupIntersection
import Langlands.GroupScheme.Torus.MultiplicativeTypeSubgroups
import Langlands.GroupScheme.Torus.DiagonalizableBaseChange
import Langlands.GroupScheme.Reductive.RootDatum
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! # Centralizers of semisimple points as centralizers of diagonalizable subgroups

Over an algebraically closed field, let `ρ : G ⟶ GL_n` be a closed embedding and `x` a
rational point of `G` whose matrix is semisimple. After a change of basis the matrix of `x`
is `diag(ev₁, …, evₙ)`. The diagonal matrices `diag(t_{c(1)}, …, t_{c(n)})`, where `c(i)` is a
fixed index with `ev_{c(i)} = ev_i`, form the image of a split torus in `GL_n`; their
intersection `H` with `G` is diagonalizable, contains `x`, and a point of `G` commutes with
`x` exactly when it commutes with all of `H`. This identifies the all-test centralizer of the
point `x` with the all-test centralizer of the diagonalizable group `H`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Matrix
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace SemisimplePointDiagonalCentralizer

/-! ### Reindexing the coordinates of a split torus -/

section Reindex

variable {n : Type} [Fintype n] (c : n → n) (S : Scheme.{u})

/-- The points of the endomorphism of `𝔾_m^n` sending `(tᵢ)` to `(t_{c(i)})`. -/
def reindexPoints (T : Over S) :
    (T ⟶ (splitTorus S (ULift.{u} n)).X) →* (T ⟶ (splitTorus S (ULift.{u} n)).X) :=
  (splitTorus.pointsEquiv (ULift.{u} n) T).symm.toMonoidHom.comp
    ((MonoidHom.pi fun i : ULift.{u} n =>
        Pi.evalMonoidHom (fun _ => Γ(T.left, ⊤)ˣ) (ULift.up (c i.down))).comp
      (splitTorus.pointsEquiv (ULift.{u} n) T).toMonoidHom)

variable {c S}

theorem pointsEquiv_reindexPoints {T : Over S} (x : T ⟶ (splitTorus S (ULift.{u} n)).X)
    (i : ULift.{u} n) :
    splitTorus.pointsEquiv (ULift.{u} n) T (reindexPoints c S T x) i =
      splitTorus.pointsEquiv (ULift.{u} n) T x ⟨c i.down⟩ := by
  simp [reindexPoints]

theorem reindexPoints_naturality {T T' : Over S} (a : T' ⟶ T)
    (x : T ⟶ (splitTorus S (ULift.{u} n)).X) :
    reindexPoints c S T' (a ≫ x) = a ≫ reindexPoints c S T x := by
  apply (splitTorus.pointsEquiv (ULift.{u} n) T').injective
  funext i
  rw [pointsEquiv_reindexPoints, splitTorus.pointsEquiv_naturality,
    splitTorus.pointsEquiv_naturality]
  change _ = Units.map _ (splitTorus.pointsEquiv (ULift.{u} n) T (reindexPoints c S T x) i)
  rw [pointsEquiv_reindexPoints]
  rfl

variable (c S)

/-- The endomorphism of `𝔾_m^n` sending `(tᵢ)` to `(t_{c(i)})`. -/
def reindexHom :
    (splitTorus.commGroupScheme S (ULift.{u} n)).toGrp ⟶
      (splitTorus.commGroupScheme S (ULift.{u} n)).toGrp :=
  homOfPoints (reindexPoints c S) (fun {_ _} a x => reindexPoints_naturality a x)

variable [DecidableEq n] (R : CommRingCat.{u})

/-- The torus of diagonal matrices `diag(t_{c(1)}, …, t_{c(n)})` in `GL_n`. -/
def collapsedTorus :
    (splitTorus.commGroupScheme (Spec R) (ULift.{u} n)).toGrp ⟶
      GeneralLinear.groupScheme n R :=
  reindexHom c (Spec R) ≫ GeneralLinear.diagonalTorus n R

variable {c R}

theorem pointsEquiv_collapsedTorus_val {T : Over (Spec R)}
    (s : T ⟶ (splitTorus (Spec R) (ULift.{u} n)).X) :
    (GeneralLinear.pointsEquiv n R T (s ≫ (collapsedTorus c R).hom.hom) :
        Matrix n n Γ(T.left, ⊤)) =
      diagonal fun i => (splitTorus.pointsEquiv (ULift.{u} n) T s ⟨c i⟩ : Γ(T.left, ⊤)) := by
  rw [collapsedTorus, Grp.comp_hom_hom, ← Category.assoc,
    GeneralLinear.pointsEquiv_diagonalTorus_val, reindexHom, comp_homOfPoints]
  congr 1
  funext i
  rw [pointsEquiv_reindexPoints]

end Reindex

/-! ### Eigenvalues of a semisimple matrix -/

private theorem exists_eigenbasis {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    {f : Module.End k (Fin n → k)} (hf : f.IsSemisimple) :
    ∃ (b : Module.Basis (Fin n) k (Fin n → k)) (ev : Fin n → k),
      ∀ j, f (b j) = ev j • b j := by
  classical
  let S : Set (Fin n → k) := ⋃ a : k, (f.eigenspace a : Set (Fin n → k))
  have hS : Submodule.span k S = ⊤ := by
    simpa only [S, Submodule.span_iUnion, Submodule.span_eq] using hf.iSup_eigenspace_eq_top
  let b₀ := Module.Basis.ofSpan hS.ge
  let e := b₀.indexEquiv (Pi.basisFun k (Fin n))
  let b := b₀.reindex e
  have hb (j : Fin n) : ∃ a : k, b j ∈ f.eigenspace a := by
    apply Set.mem_iUnion.mp
    exact Module.Basis.ofSpan_subset hS.ge ⟨e.symm j, (b₀.reindex_apply e j).symm⟩
  choose ev hev using hb
  exact ⟨b, ev, fun j => Module.End.mem_eigenspace_iff.mp (hev j)⟩

/-- A semisimple rational matrix becomes diagonal after a rational change of basis. -/
theorem exists_diagonal_conjugate {k : Type u} [Field k] [IsAlgClosed k]
    {H : GroupScheme (Spec (CommRingCat.of k))} {n : ℕ} (ρ : MatrixRepresentation H (Fin n))
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ H.X)
    (hx : Module.End.IsSemisimple (Matrix.toLin' (ρ.rationalMatrix x : Matrix (Fin n) (Fin n) k))) :
    ∃ (g : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
        (GeneralLinear.groupScheme (Fin n) (CommRingCat.of k)).X) (ev : Fin n → k),
      ((ρ.conjugate g).rationalMatrix x : Matrix (Fin n) (Fin n) k) = diagonal ev := by
  obtain ⟨b, ev, hb⟩ := exists_eigenbasis hx
  let c := MatrixRepresentation.basisCoordinateGL b
  let A : Matrix (Fin n) (Fin n) k := ρ.rationalMatrix x
  let D : Matrix (Fin n) (Fin n) k := Matrix.diagonal ev
  have hcols : A * (↑c⁻¹ : Matrix (Fin n) (Fin n) k) =
      (↑c⁻¹ : Matrix (Fin n) (Fin n) k) * D := by
    ext i j
    change (A * (↑c⁻¹ : Matrix (Fin n) (Fin n) k)) i j =
      ((↑c⁻¹ : Matrix (Fin n) (Fin n) k) * Matrix.diagonal ev) i j
    rw [Matrix.mul_diagonal]
    change (A *ᵥ b j) i = b j i * ev j
    simpa only [Matrix.toLin'_apply, Pi.smul_apply, smul_eq_mul, mul_comm (ev j) (b j i)]
      using congrFun (hb j) i
  refine ⟨MatrixRepresentation.basisCoordinatePoint b, ev, ?_⟩
  rw [MatrixRepresentation.conjugate_rationalMatrix,
    MatrixRepresentation.rationalMatrix_basisCoordinatePoint]
  change (↑c : Matrix (Fin n) (Fin n) k) * A * (↑c⁻¹ : Matrix (Fin n) (Fin n) k) = D
  rw [Matrix.mul_assoc, hcols, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.one_mul]

/-- Every finite family has a choice of representative indices that depends only on the
value. -/
theorem exists_representative {n : ℕ} {k : Type u} (ev : Fin n → k) :
    ∃ c : Fin n → Fin n, (∀ i, ev (c i) = ev i) ∧ ∀ i j, ev i = ev j → c i = c j := by
  have key : ∀ (a b : k) (ha : ∃ j, ev j = a) (hb : ∃ j, ev j = b), a = b →
      Classical.choose ha = Classical.choose hb := by
    rintro a b ha hb rfl
    rfl
  exact ⟨fun i => Classical.choose (⟨i, rfl⟩ : ∃ j, ev j = ev i),
    fun i => Classical.choose_spec (⟨i, rfl⟩ : ∃ j, ev j = ev i),
    fun i j h => key _ _ _ _ h⟩

end SemisimplePointDiagonalCentralizer

open SemisimplePointDiagonalCentralizer in
/-- **Centralizers of semisimple points.** Over an algebraically closed field, let
`ρ : G ⟶ GL_n` be a closed embedding and `x` a rational point of `G` with semisimple matrix.
There is a commutative group scheme of multiplicative type `H` with a homomorphism
`i : H ⟶ G` whose all-test centralizer is the all-test centralizer of `x`. -/
theorem exists_multiplicativeType_torusCentralizer_eq_pointCentralizer
    {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} {n : ℕ} (ρ : MatrixRepresentation G (Fin n))
    (hρ : IsClosedSubgroup ρ) (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X)
    (hx : Module.End.IsSemisimple (Matrix.toLin' (ρ.rationalMatrix x : Matrix (Fin n) (Fin n) k))) :
    ∃ (H : CommGroupScheme (Spec (CommRingCat.of k))) (i : H.toGrp ⟶ G),
      IsMultiplicativeType H.toGrp ∧ torusCentralizer i = G.pointCentralizer x := by
  classical
  obtain ⟨g, ev, hg⟩ := exists_diagonal_conjugate ρ x hx
  obtain ⟨c, hcev, hc⟩ := exists_representative ev
  let R := CommRingCat.of k
  let ρ' := ρ.conjugate g
  have hρ' : IsClosedSubgroup ρ' :=
    hρ.comp_iso ((GeneralLinear.groupScheme (Fin n) R).innerIso g)
  have : IsClosedImmersion ρ'.hom.hom.left := hρ'
  have : Mono ρ'.hom.hom := Over.mono_of_mono_left _
  let τ := collapsedTorus c R
  obtain ⟨Λ, _, _, ⟨e⟩⟩ := exists_diagonalizableIso_of_isClosedSubgroup_splitTorus
    (isSplitTorus_splitTorus (ULift.{u} (Fin n))) (subgroupIntersectionFst τ ρ')
    (isClosedSubgroup_subgroupIntersectionFst τ hρ')
  let D := Diagonalizable.groupScheme R Λ
  let i : D.toGrp ⟶ G := e.inv ≫ subgroupIntersectionSnd τ ρ'
  refine ⟨D, i, ⟨k, inferInstance, inferInstance, Λ, inferInstance, inferInstance,
    ⟨Diagonalizable.baseChangeIso _ Λ⟩⟩, ?_⟩
  -- the eigenvalues are units
  have hunit : ∀ a, IsUnit (ev a) := by
    have h := (ρ'.rationalMatrix x).isUnit
    rw [hg] at h
    exact Pi.isUnit_iff.mp (Matrix.isUnit_diagonal.mp h)
  -- the point of the split torus lying over `x`
  let u : ULift.{u} (Fin n) → Γ((Over.mk (𝟙 (Spec R))).left, ⊤)ˣ :=
    fun a => Units.map (Scheme.ΓSpecIso R).inv.hom.toMonoidHom (hunit a.down).unit
  let s := (splitTorus.pointsEquiv (ULift.{u} (Fin n)) (Over.mk (𝟙 (Spec R)))).symm u
  have hs : s ≫ τ.hom.hom = x ≫ ρ'.hom.hom := by
    apply (GeneralLinear.pointsEquiv (Fin n) R _).injective
    apply Units.ext
    rw [pointsEquiv_collapsedTorus_val]
    ext a b
    apply (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.injective
    have hx' : (Scheme.ΓSpecIso R).hom.hom
        ((GeneralLinear.pointsEquiv (Fin n) R _ (x ≫ ρ'.hom.hom) :
          Matrix (Fin n) (Fin n) Γ((Over.mk (𝟙 (Spec R))).left, ⊤)) a b) =
        diagonal ev a b := congrArg (fun M : Matrix (Fin n) (Fin n) k => M a b) hg
    change _ = (Scheme.ΓSpecIso R).hom.hom _
    rw [hx']
    by_cases hab : a = b
    · subst hab
      simp only [u, s, diagonal_apply_eq, MulEquiv.apply_symm_apply, Units.coe_map,
        IsUnit.unit_spec, hcev]
      exact (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.apply_symm_apply (ev a)
    · simp [hab]
  let pb := subgroupIntersection_isPullback τ ρ'
  let t : Over.mk (𝟙 (Spec R)) ⟶ D.X := pb.lift s x hs ≫ e.hom.hom.hom
  have ht : t ≫ i.hom.hom = x := by
    have he : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := by
      rw [← Grp.comp_hom_hom, e.hom_inv_id]
      rfl
    simp only [t, i, Grp.comp_hom_hom]
    rw [Category.assoc, ← Category.assoc e.hom.hom.hom, he, Category.id_comp, pb.lift_snd]
  -- the universal diagonal
  let u0 : D.X ⟶ (splitTorus (Spec R) (ULift.{u} (Fin n))).X :=
    (e.inv ≫ subgroupIntersectionFst τ ρ').hom.hom
  let d : Fin n → Γ(D.X.left, ⊤) := fun a =>
    (splitTorus.pointsEquiv (ULift.{u} (Fin n)) D.X u0 ⟨c a⟩ : Γ(D.X.left, ⊤))
  have hd : ((ρ'.restrict i).pointMatrix D.X (𝟙 D.X) :
      Matrix (Fin n) (Fin n) Γ(D.X.left, ⊤)) = diagonal d := by
    rw [MatrixRepresentation.pointMatrix_restrict, Category.id_comp,
      MatrixRepresentation.pointMatrix_apply]
    have hcomm : i.hom.hom ≫ ρ'.hom.hom = u0 ≫ τ.hom.hom := by
      simp only [i, u0, ← Grp.comp_hom_hom, Category.assoc, subgroupIntersection_condition]
    rw [hcomm, pointsEquiv_collapsedTorus_val]
  have hev : ∀ a, rationalEval t (d a) = ev a := by
    intro a
    have h := map_rationalEval_pointMatrix (ρ'.restrict i) t
    have h2 := congrArg (fun M : GL (Fin n) k => (M : Matrix (Fin n) (Fin n) k) a a) h
    simp only [Matrix.GeneralLinearGroup.map_apply] at h2
    rw [hd, MatrixRepresentation.rationalMatrix_restrict, ht, hg] at h2
    simpa using h2
  have hsep : ∀ a b, d a ≠ d b → rationalEval t (d a - d b) ≠ 0 := by
    intro a b hab
    rw [map_sub, hev, hev, sub_ne_zero]
    intro h
    exact hab (by simp only [d, hc a b h])
  apply le_antisymm
  · have h1 := TorusGenericPointCentralizer.torusCentralizer_le_pointCentralizer i t
    rwa [ht] at h1
  · intro Z a ha
    rw [mem_pointCentralizer, ← ht] at ha
    exact StronglyRegularTorusPoint.mem_centralizer_of_separating ρ' i d hd t hsep a ha

end Langlands.GroupScheme
