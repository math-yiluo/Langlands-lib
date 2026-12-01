import Langlands.AbelianScheme.NodalPicardLocalSections
import Langlands.AbelianScheme.SemistableNormalizationStatement
import Langlands.AbelianScheme.SemistablePicardZeroSemiabelianStatement
import Langlands.AbelianScheme.CurveJacobianPair
import Langlands.GroupScheme.LocalSectionSmooth
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import WeilConjectures.AlgebraicGeometry.Picard.RationalPoint

/-! # `Pic⁰` of a semistable curve is semiabelian, from the normalization sequence -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The existence of the normalization of a proper semistable curve over an algebraically closed
field, the description of line bundles trivial on the normalization by a split torus, and the
local lifting of line bundles from the normalization give the semiabelian structure of the
identity component of the Picard scheme (Bosch, Lütkebohmert and Raynaud, *Néron models*, §9.2,
Example 8). -/
def SemistablePicardZeroSemiabelianReductionStatement : Prop :=
  SemistableNormalizationStatement.{u} → NodalPicardKernelStatement.{u} →
    NodalPicardLocalLiftStatement.{u} → SemistablePicardZeroSemiabelianStatement.{u}

/-- A nonempty quasi-compact scheme locally of finite type over an algebraically closed field
has a rational point. -/
theorem exists_section_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f] [Nonempty Y] :
    ∃ σ : Spec (.of K) ⟶ Y, σ ≫ f = 𝟙 _ := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨y, -, hy⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := Y))
  exact ⟨pointOfClosedPoint f y hy, pointOfClosedPoint_comp f y hy⟩

namespace NodalPicardData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} (S : NodalPicardData p)

/-- The normalization map has local sections over the product of the Jacobians, in the form
required by `GroupScheme.smooth_of_local_sections`. -/
theorem exists_opens_section (hlift : NodalPicardLocalLiftStatement.{u})
    (a : S.jacobian.X.left) :
    ∃ (U : S.jacobian.X.left.Opens) (s : U.toScheme ⟶ S.P.X.left),
      a ∈ U ∧ s ≫ (CommGroupScheme.groupHom S.normalizationMap).hom.hom.left = U.ι := by
  obtain ⟨V, f, hf, s, ha, hs⟩ := S.exists_local_section hlift a
  refine ⟨f.opensRange, f.isoOpensRange.inv ≫ s, ha, ?_⟩
  rw [Category.assoc, hs, Scheme.Hom.isoOpensRange_inv_comp]

/-- **The normalization sequence.** The identity component `P` of the Picard scheme is an
extension of the product of the Jacobians of the components of the normalization by the split
torus of `NodalPicardKernelStatement`. -/
def splitSemiabelianPresentation (hlift : NodalPicardLocalLiftStatement.{u}) :
    SplitSemiabelianPresentation S.P where
  torusRank := S.r
  quotient := S.jacobian
  quotientMap := S.normalizationMap
  smooth := by
    have := S.smooth_kernel
    exact GroupScheme.smooth_of_local_sections (CommGroupScheme.groupHom S.normalizationMap)
      (S.exists_opens_section hlift)
  surjective :=
    GroupScheme.surjective_of_local_sections _ (S.exists_opens_section hlift)
  torusIso := S.torusIso

end NodalPicardData

/-- `Pic⁰` of a proper semistable curve over an algebraically closed field is an extension of
an abelian variety by a split torus, given the normalization, the torus kernel and the local
lifting statements. -/
theorem semistablePicardZeroSemiabelianReduction :
    SemistablePicardZeroSemiabelianReductionStatement.{u} := by
  intro hnorm hker hlift k _ _ X p P hp hX hP
  obtain ⟨Q, e, i, he, hi⟩ := hP
  obtain ⟨D⟩ := hnorm k X p hp hX
  obtain ⟨hred, hconn, -, -⟩ := hX
  obtain ⟨r, 𝓛, h₁, h₂, h₃, h₄⟩ := hker k X p D hp hconn
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain ⟨σ, hσ⟩ := exists_section_of_isAlgClosed p
  have hf : ∀ T : Over (Spec (.of k)), IsIso (pushforwardUnitMap (pullback.snd p T.hom)) := by
    let : X.Over (Spec (.of k)) := ⟨p⟩
    have : IsProper (X ↘ Spec (.of k)) := hp
    exact isIso_pushforwardUnitMap_pullback_snd
  have hC : ∀ j, ∃ σ : Spec (.of k) ⟶ D.C j, σ ≫ D.c j = 𝟙 _ := fun j ↦ by
    have : ConnectedSpace (D.C j) := GeometricallyConnected.connectedSpace_of_subsingleton (D.c j)
    exact exists_section_of_isAlgClosed (D.c j)
  choose σC hσC using hC
  have hc : ∀ j (T : Over (Spec (.of k))),
      IsIso (pushforwardUnitMap (pullback.snd (D.c j) T.hom)) := fun j ↦ by
    let : (D.C j).Over (Spec (.of k)) := ⟨D.c j⟩
    have : IsProper (D.C j ↘ Spec (.of k)) := D.isProper_c j
    have : GeometricallyConnected (D.C j ↘ Spec (.of k)) := D.geometricallyConnected_c j
    have : Smooth (D.C j ↘ Spec (.of k)) := D.smooth_c j
    have : GeometricallyReduced (D.C j ↘ Spec (.of k)) := Smooth.geometricallyReduced _
    exact isIso_pushforwardUnitMap_pullback_snd
  have hJ : ∀ j, ∃ (J : AbelianScheme (Spec (.of k)))
      (rJ : (picardFunctorDegree (D.c j) 0).obj.RepresentableBy J.X),
      IsPicardZeroMul (D.c j) rJ := fun j ↦ by
    obtain ⟨J, F, rJ, hrJ, -⟩ := exists_isCurveJacobianPair (D.c j)
    exact ⟨J, rJ, hrJ⟩
  choose J rJ hrJ using hJ
  let S : NodalPicardData p :=
    { Q := Q, e := e, he := he, P := P, i := i, hi := hi, D := D, σ := σ, hσ := hσ, hf := hf,
      σC := σC, hσC := hσC, hc := hc, J := J, rJ := rJ, hrJ := hrJ, r := r, 𝓛 := 𝓛,
      map_mul := h₁, map_baseChange := h₂, exists_eq := h₃, eq_one := h₄ }
  exact ⟨P, 𝟙 P, GroupScheme.RelativeIdentityComponent.isRelativeIdentityComponent_id hi,
    ⟨S.splitSemiabelianPresentation hlift⟩⟩

end Langlands.AbelianScheme
