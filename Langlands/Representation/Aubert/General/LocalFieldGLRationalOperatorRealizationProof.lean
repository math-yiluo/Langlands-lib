import Langlands.Representation.Aubert.General.LocalFieldGLRationalOperatorRealizationStatement
import Langlands.Representation.Aubert.General.LocalFieldGLRationalFunctorsProof
import Langlands.Representation.Aubert.General.LocalFieldMatrixParabolicPreservationProof
import Langlands.Representation.Aubert.General.OperatorTransport

/-! # Rational-point realization of the GL Aubert operator

The finite-length and exactness properties of the matrix normalized functors
transfer to the literal rational-point parabolic family of `GL_n` through the
actual functor squares for the continuous rational-point equivalence. The
induced squares on exact finite-length Grothendieck groups identify the two
unadjusted alternating operators of Aubert's Definition 1.5. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily.GL

open Langlands.AlgebraicGeometry.PointTopology
open GroupScheme SmoothRep FiniteLengthGrothendieckGroup

universe u v

section FunctorSquare

variable {A B C D : Type u} [Group A] [Group B] [Group C] [Group D]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
  {Φ : SmoothRep.{0,u,max (u + 1) v} ℂ A ⥤ SmoothRep.{0,u,max (u + 1) v} ℂ B}
  {Ψ : SmoothRep.{0,u,max (u + 1) v} ℂ C ⥤ SmoothRep.{0,u,max (u + 1) v} ℂ D}
  (eA : C ≃ₜ* A) (eB : D ≃ₜ* B)
  (cmp : Φ ⋙ pullbackFunctor eB ≅ pullbackFunctor eA ⋙ Ψ)

include eA eB cmp in
/-- If `Φ` followed by pullback along `eB` is isomorphic to pullback along
`eA` followed by `Ψ`, finite-length and short-exact preservation pass from `Φ`
to `Ψ`: precomposing with pullback along `eA.symm` writes `Ψ` as a composite of
`Φ` with two pullbacks. -/
private theorem preservation_of_functorSquare
    (hl : PreservesFiniteLength Φ) (hx : PreservesFiniteLengthShortExact Φ) :
    PreservesFiniteLength Ψ ∧ PreservesFiniteLengthShortExact Ψ := by
  let a := pullbackFunctor.{u,u,max (u + 1) v} eA
  let a' := pullbackFunctor.{u,u,max (u + 1) v} eA.symm
  let b := pullbackFunctor.{u,u,max (u + 1) v} eB
  let cancel : a' ⋙ a ≅ 𝟭 _ := NatIso.ofComponents
    (GroupTransport.pullbackPullbackSymmIso eA) (fun _ => by rfl)
  let cmp' : a' ⋙ (Φ ⋙ b) ≅ Ψ :=
    Functor.isoWhiskerLeft a' cmp ≪≫ (Functor.associator a' a Ψ).symm ≪≫
      Functor.isoWhiskerRight cancel Ψ ≪≫ Functor.leftUnitor Ψ
  have ha := pullbackFunctor_preservesFiniteLength.{u,u,max (u + 1) v} eA.symm
  have hb := pullbackFunctor_preservesFiniteLength.{u,u,max (u + 1) v} eB
  have hax := pullbackFunctor_preservesShortExact.{u,u,max (u + 1) v} eA.symm
  have hbx := pullbackFunctor_preservesShortExact.{u,u,max (u + 1) v} eB
  exact ⟨(ha.comp (hl.comp hb)).of_iso cmp',
    (PreservesFiniteLengthShortExact.comp ha hax
      (PreservesFiniteLengthShortExact.comp hl hx hbx)).of_iso cmp'⟩

include cmp in
/-- A functor square through pullbacks induces a commutative square of the
induced maps on exact finite-length Grothendieck groups. -/
private theorem classMap_of_functorSquare
    (hl : PreservesFiniteLength Φ) (hx : PreservesFiniteLengthShortExact Φ)
    (hl' : PreservesFiniteLength Ψ) (hx' : PreservesFiniteLengthShortExact Ψ) :
    (FiniteLengthGrothendieckGroup.pullback eB).comp (map Φ hl hx) =
      (map Ψ hl' hx').comp (FiniteLengthGrothendieckGroup.pullback eA) := by
  have hA := pullbackFunctor_preservesFiniteLength.{u,u,max (u + 1) v} eA
  have hAx := pullbackFunctor_preservesShortExact.{u,u,max (u + 1) v} eA
  have hB := pullbackFunctor_preservesFiniteLength.{u,u,max (u + 1) v} eB
  have hBx := pullbackFunctor_preservesShortExact.{u,u,max (u + 1) v} eB
  calc
    _ = map _ (hl.comp hB) (PreservesFiniteLengthShortExact.comp hl hx hBx) :=
      (map_comp _ _ hl hx hB hBx _ _).symm
    _ = map _ (hA.comp hl') (PreservesFiniteLengthShortExact.comp hA hAx hx') :=
      map_eq_of_iso cmp _ _ _ _
    _ = _ := map_comp _ _ hA hAx hl' hx' _ _

end FunctorSquare

set_option maxHeartbeats 1200000 in
/-- For any family `P, M, U` indexed by root subsets that a continuous group
isomorphism `e` matches with the block parabolics, Levis and radicals through
a sign-preserving bijection `idx`, the matrix properties give the family's
finite-length properties and the two alternating operators agree under exact
Grothendieck pullback along `e`. -/
private theorem realizeOperator_of_functorSquares
    {F : Type u} [Field F] (T : LocalFieldData F) (n : ℕ)
    {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {Root : Type u} [Fintype Root]
    (P M U : Finset Root → Subgroup H)
    (dec : ∀ J, IsSemidirectDecomposition (P J) (M J) (U J))
    (hU : ∀ J, IsClosed (U J : Set H))
    (idx : Langlands.GeneralLinear.BlockShape n ≃ Finset Root)
    (hSign : ∀ B, (-1 : ℤ) ^ (idx B).card = (-1 : ℤ) ^ (n - B.length))
    (hmod : Parabolic.LocalFieldGeneralLinearModulusCompatibilityStatement.{u})
    (hMat : LocalFieldMatrixParabolicExactLength.{u,v} T n) :
    letI := T.topology
    ∀ (e : H ≃ₜ* Langlands.GeneralLinear n F),
      (∀ B x, x ∈ P (idx B) ↔ e x ∈ B.parabolic F) →
      (∀ B x, x ∈ M (idx B) ↔ e x ∈ B.leviSubgroup F) →
      (∀ B x, x ∈ U (idx B) ↔ e x ∈ B.unipotentSubgroup F) →
      (∀ J, ParabolicFiniteLength.{u,max (u + 1) v} (dec J) (hU J)) ∧
      ∀ (hRat : ∀ J, ParabolicFiniteLength.{u,max (u + 1) v} (dec J) (hU J))
        (hMat' : LocalFieldMatrixParabolicExactLength.{u,v} T n),
        let p := FiniteLengthGrothendieckGroup.pullback.{u,u,max (u + 1) v} e
        p.comp (localFieldMatrixAlternatingOperator T n hMat') =
          (alternatingOperator.{u,u,max (u + 1) v} P M U dec hU hRat).comp p := by
  let _ := T.topology
  intro e hP hM hR
  have hSquare (B : Langlands.GeneralLinear.BlockShape n) :=
    localFieldGLFunctors_of_subgroupEquiv.{u,v} T B (dec (idx B)) (hU (idx B))
      hmod e (hP B) (hM B) (hR B)
  let p := FiniteLengthGrothendieckGroup.pullback.{u,u,max (u + 1) v} e
  have hRat (J : Finset Root) : ParabolicFiniteLength.{u,max (u + 1) v} (dec J) (hU J) := by
    obtain ⟨B, rfl⟩ := idx.surjective J
    obtain ⟨⟨α, _⟩, ⟨β, _⟩⟩ := hSquare B
    obtain ⟨hi, hix⟩ := preservation_of_functorSquare _ e α (hMat B).1 (hMat B).2.1
    obtain ⟨hr, hrx⟩ := preservation_of_functorSquare e _ β (hMat B).2.2.1 (hMat B).2.2.2
    exact ⟨hi, hix, hr, hrx⟩
  refine ⟨hRat, ?_⟩
  intro hRat' hMat'
  let term := alternatingTerm.{u,u,max (u + 1) v} P M U dec hU hRat'
  have hTerm (B : Langlands.GeneralLinear.BlockShape n) :
      p.comp ((map (T.normalizedParabolicInductionFunctor B) (hMat' B).1 (hMat' B).2.1).comp
        (map (T.normalizedJacquetFunctor B) (hMat' B).2.2.1 (hMat' B).2.2.2)) =
        (term (idx B)).comp p := by
    obtain ⟨⟨α, _⟩, ⟨β, _⟩⟩ := hSquare B
    let hB := hMat' B
    let hJ := hRat' (idx B)
    have hI := classMap_of_functorSquare _ e α hB.1 hB.2.1 hJ.1 hJ.2.1
    have hR' := classMap_of_functorSquare e _ β hB.2.2.1 hB.2.2.2 hJ.2.2.1 hJ.2.2.2
    rw [← LinearMap.comp_assoc, hI, LinearMap.comp_assoc, hR']
    rfl
  let _ : Fintype (Langlands.GeneralLinear.BlockShape n) := Fintype.ofFinite _
  apply LinearMap.ext
  intro x
  simp only [localFieldMatrixAlternatingOperator, alternatingOperator, LinearMap.comp_apply,
    LinearMap.sum_apply, map_sum]
  refine Fintype.sum_equiv idx _ _ fun B => ?_
  simp only [LinearMap.smul_apply, map_zsmul]
  rw [← hSign B]
  exact congrArg (((-1 : ℤ) ^ (idx B).card) • ·) (LinearMap.congr_fun (hTerm B) x)

set_option maxHeartbeats 850000 in
/-- The GL finite-length theorem supplies the premises of the literal
rational-point operator through the actual functor comparison. -/
theorem localFieldGLRationalOperatorRealization :
    LocalFieldGLRationalOperatorRealizationStatement.{u,v} := by
  intro F _ T n ν hν G e iD hG hi hgen dec hU p
  let _ := T.topology
  let _ := T.valuativeRel
  let _ := T.localField
  let _ := T.fieldT2
  let _ : TopologicalSpace (RationalPoint F G.X) := pointTopology
  let _ : IsTopologicalGroup (RationalPoint F G.X) :=
    GroupScheme.GeneralLinear.rationalPoints_isTopologicalGroup n F
  let _ := T.generalLinearLocallyCompactSpace n
  let _ := T.generalLinearNonarchimedean n
  let _ : LocallyCompactSpace (RationalPoint F G.X) :=
    e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let _ : NonarchimedeanGroup (RationalPoint F G.X) :=
    NonarchimedeanGroup.nonarchimedean_of_emb e.symm.toMonoidHom
      e.symm.toHomeomorph.isOpenEmbedding
  let _ : T2Space (RationalPoint F G.X) := e.toHomeomorph.isEmbedding.t2Space
  let _ := simpleRelativeRootFintype iD
    (relativeRootSystem F G hG _ iD hi) hi.isSplitSubtorus.1 ν
  let idx := blockRootSubsetEquiv F ν hν
  have hMat := localFieldMatrixParabolicPreservation.{u,v} F T n
  exact ⟨hMat, realizeOperator_of_functorSquares T n (parabolic iD ν) (levi iD ν)
    (unipotent iD ν) dec hU idx (blockRootSubsetEquiv_sign F ν hν)
    Parabolic.localFieldGeneralLinearModulusCompatibility hMat e
    (fun B x => SetLike.ext_iff.mp (parabolic_blockRootSubsetEquiv F ν hν B) x)
    (fun B x => SetLike.ext_iff.mp (levi_blockRootSubsetEquiv F ν hν B) x)
    (fun B x => SetLike.ext_iff.mp (unipotent_blockRootSubsetEquiv F ν hν B) x)⟩

end Langlands.Aubert.General.RationalPointFamily.GL
