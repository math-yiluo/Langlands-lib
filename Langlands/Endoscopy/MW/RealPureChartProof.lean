import Langlands.Endoscopy.MW.PureFrame
import Langlands.GroupScheme.Derived.Functoriality
import Langlands.GroupScheme.Derived.FieldBaseChangeAssembly
import Langlands.GroupScheme.SimplyConnected.CoverComparison
import Langlands.GroupScheme.SimplyConnected.FieldExtensionProof
import Langlands.GroupScheme.SimplyConnected.DerivedCoverProof
import Langlands.GroupScheme.LocalGroupIsoBaseChangeEquivalence
import Langlands.GroupScheme.InnerCocycleDescent
import Langlands.GroupScheme.GaloisCocycleConstruction
import Langlands.GroupScheme.Rational.FiniteGaloisFormReductive
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Realization of a simply connected cocycle on a real component -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
namespace PureChart

private def derivedIso {S : Scheme} {G H D E : GroupScheme S} {d : D ⟶ G} {e : E ⟶ H}
    (hd : IsDerivedSubgroup d) (he : IsDerivedSubgroup e) (f : G ≅ H) : D ≅ E where
  hom := hd.map he f.hom
  inv := he.map hd f.inv
  hom_inv_id := by
    apply hd.isRepresentedBy.hom_ext
    rw [Category.assoc, he.map_comp, hd.map_comp_assoc, f.hom_inv_id,
      Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply he.isRepresentedBy.hom_ext
    rw [Category.assoc, hd.map_comp, he.map_comp_assoc, f.inv_hom_id,
      Category.comp_id, Category.id_comp]

private theorem scIso {k : Type} [Field k] {G H D E S T : GroupScheme (Spec (CommRingCat.of k))}
    {d : D ⟶ G} {e : E ⟶ H} {π : S ⟶ D} {ρ : T ⟶ E}
    (hd : IsDerivedSubgroup d) (he : IsDerivedSubgroup e)
    (hπ : IsSimplyConnectedCover π) (hρ : IsSimplyConnectedCover ρ) (f : G ≅ H) :
    ∃! a : S ≅ T, a.hom ≫ ρ ≫ e = (π ≫ d) ≫ f.hom := by
  let b := derivedIso hd he f
  have hb : b.hom ≫ e = d ≫ f.hom := hd.map_comp he _
  refine ⟨hπ.isoOver hρ b, ?_, ?_⟩
  · dsimp only
    rw [← Category.assoc, hπ.isoOver_hom_comp, Category.assoc, hb, Category.assoc]
  · intro a ha
    apply Iso.ext
    apply hπ.hom_eq_isoOver hρ b
    apply he.isRepresentedBy.hom_ext
    rw [Category.assoc, ha, Category.assoc, Category.assoc, hb]

private abbrev Test := Over (Spec (CommRingCat.of ℝ))
private abbrev bc := GroupScheme.baseChange (barSpec ℝ).hom

variable {A B : Component ℝ}

private def Lifts (e : LocalGroupIso B.G A.G (barSpec ℝ))
    (s : LocalGroupIso B.sc A.sc (barSpec ℝ)) : Prop :=
  ∀ {T : Test} (a : T ⟶ barSpec ℝ) (x : T ⟶ B.sc.X),
    A.project (s.toFun a x) = e.toFun a (B.project x)

private theorem lifts_iff (e : LocalGroupIso B.G A.G (barSpec ℝ))
    (s : LocalGroupIso B.sc A.sc (barSpec ℝ)) :
    Lifts (A := A) (B := B) e s ↔
      s.toBaseChangeIso.hom ≫ bc.map (A.π ≫ A.d) = bc.map (B.π ≫ B.d) ≫ e.toBaseChangeIso.hom := by
  constructor
  · intro h
    apply hom_ext_points
    intro T x
    apply (baseChangePointsEquiv (barSpec ℝ).hom A.G T).injective
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
      baseChangePointsEquiv_comp, s.toBaseChangeIso_hom_points,
      e.toBaseChangeIso_hom_points, baseChangePointsEquiv_comp]
    exact h _ _
  · intro h T a x
    let y := (LocalGroupIso.coverPointsEquiv B.sc a).symm x
    have hy : LocalGroupIso.coverPointsEquiv B.sc a y = x :=
      (LocalGroupIso.coverPointsEquiv B.sc a).apply_symm_apply _
    rw [← LocalGroupIso.ofBaseChangeIso_toBaseChangeIso s,
      ← LocalGroupIso.ofBaseChangeIso_toBaseChangeIso e]
    change LocalGroupIso.coverPointsEquiv A.sc a (y ≫ s.toBaseChangeIso.hom.hom.hom) ≫
        (A.π ≫ A.d).hom.hom =
      LocalGroupIso.coverPointsEquiv A.G a
        ((LocalGroupIso.coverPointsEquiv B.G a).symm (x ≫ (B.π ≫ B.d).hom.hom) ≫
          e.toBaseChangeIso.hom.hom.hom)
    have hy' : (LocalGroupIso.coverPointsEquiv B.G a).symm (x ≫ (B.π ≫ B.d).hom.hom) =
        y ≫ (bc.map (B.π ≫ B.d)).hom.hom := by
      apply (LocalGroupIso.coverPointsEquiv B.G a).injective
      rw [MulEquiv.apply_symm_apply, LocalGroupIso.coverPointsEquiv_comp, hy]
    rw [hy', ← LocalGroupIso.coverPointsEquiv_comp, Category.assoc, Category.assoc,
      ← Grp.comp_hom_hom, h, Grp.comp_hom_hom]

private theorem uniqueLift (e : LocalGroupIso B.G A.G (barSpec ℝ)) :
    ∃! s, Lifts (A := A) (B := B) e s := by
  have hd (D : Component ℝ) : IsDerivedSubgroup (bc.map D.d) := by
    let : IsAffineHom D.G.X.hom := D.reductive.isAffineHom
    exact D.derived.baseChange_of_eq _ (derivedSubgroup_baseChange_eq_of_field _ _)
  have hπ (D : Component ℝ) : IsSimplyConnectedCover (bc.map D.π) :=
    isSimplyConnectedCover_fieldExtension ℝ (AlgebraicClosure ℝ) _ _ _ D.cover
  obtain ⟨a, ha, hu⟩ := scIso (hd B) (hd A) (hπ B) (hπ A) e.toBaseChangeIso
  refine ⟨LocalGroupIso.ofBaseChangeIso a, ?_, ?_⟩
  · dsimp only
    rw [lifts_iff]
    erw [LocalGroupIso.toBaseChangeIso_ofBaseChangeIso (U := barSpec ℝ) (G := B.sc)
      (H := A.sc) a, Functor.map_comp, Functor.map_comp]
    exact ha
  · intro t ht
    rw [lifts_iff, Functor.map_comp, Functor.map_comp] at ht
    rw [← hu t.toBaseChangeIso ht, LocalGroupIso.ofBaseChangeIso_toBaseChangeIso]

private def conjugateLift (s : LocalGroupIso B.sc A.sc (barSpec ℝ))
    (σ : Field.absoluteGaloisGroup ℝ) (p : barSpec ℝ ⟶ A.sc.X) :
    LocalGroupIso B.sc A.sc (barSpec ℝ) where
  toFun a := (s.toFun (a ≫ galArrow σ)).trans (MulAut.conj (a ≫ p))
  naturality t a x := by
    change MulAut.conj ((t ≫ a) ≫ p) (s.toFun ((t ≫ a) ≫ galArrow σ) (t ≫ x)) =
      t ≫ MulAut.conj (a ≫ p) (s.toFun (a ≫ galArrow σ) x)
    rw [Category.assoc, Category.assoc, s.naturality, MulAut.conj_apply, MulAut.conj_apply,
      MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]

private theorem ofGroupChart (p : Field.absoluteGaloisGroup ℝ → (barSpec ℝ ⟶ A.sc.X))
    (e : LocalGroupIso B.G A.G (barSpec ℝ))
    (he : ∀ σ {T : Test} (a : T ⟶ barSpec ℝ) (x : T ⟶ B.G.X),
      e.toFun a x = MulAut.conj (A.project (a ≫ p σ)) (e.toFun (a ≫ galArrow σ) x)) :
    Nonempty (PureChart A p) := by
  obtain ⟨s, hs, hu⟩ := uniqueLift (A := A) (B := B) e
  refine ⟨⟨B, e, s, hs, he, ?_⟩⟩
  intro σ T a x
  let t := conjugateLift (A := A) (B := B) s σ (p σ)
  have ht : Lifts (A := A) (B := B) e t := by
    intro Z b y
    change A.project (MulAut.conj (b ≫ p σ) (s.toFun (b ≫ galArrow σ) y)) = _
    rw [he σ b, ← hs (b ≫ galArrow σ) y, MulAut.conj_apply, MulAut.conj_apply]
    unfold Component.project
    rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]
  exact congrArg (fun v : LocalGroupIso B.sc A.sc (barSpec ℝ) => v.toFun a x) (hu t ht).symm

private theorem ofCocycle [FiniteDimensional ℝ (AlgebraicClosure ℝ)]
    [IsGalois ℝ (AlgebraicClosure ℝ)]
    (p : Field.absoluteGaloisGroup ℝ → (barSpec ℝ ⟶ A.sc.X))
    (hp : Frame.IsCocycle A p) : Nonempty (PureChart A p) := by
  let ξ := GaloisCocycle.ofValues (k := ℝ) (L := AlgebraicClosure ℝ) (G := A.sc) p hp.2
  let ζ := ξ.map (A.π ≫ A.d)
  obtain ⟨hs, hf, _⟩ := fieldExtension_fpqc ℝ (AlgebraicClosure ℝ)
  let : IsAffineHom A.G.X.hom := A.reductive.isAffineHom
  let : IsAffine (barSpec ℝ).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (AlgebraicClosure ℝ))))
  let : IsAffineHom (bc.obj A.G).X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd A.G.X.hom (barSpec ℝ).hom))
  have hA : IsAffine (bc.obj A.G).X.left :=
    isAffine_of_isAffineHom (bc.obj A.G).X.hom
  let U := ζ.innerTwist hA hf hs
  have hU : IsConnectedReductive U.obj :=
    finiteGaloisFormConnectedReductive ℝ (AlgebraicClosure ℝ) A.G U.obj U.chart.symm A.reductive
  obtain ⟨D, S, d, π, hd⟩ := simplyConnectedDerivedCoverExistence ℝ U.obj hU
  let C : Component ℝ := ⟨U.obj, hU, D, d, hd.isDerivedSubgroup, S, π, hd.isSimplyConnectedCover⟩
  refine ofGroupChart (A := A) (B := C) p U.chart ?_
  intro σ T a x
  have hξ : ξ.toFun a (a ≫ galArrow σ) = a ≫ p σ := by
    have hv : ξ.toFun (𝟙 _) (galArrow σ) = p σ :=
      GaloisCocycle.value_ofValues (k := ℝ) (L := AlgebraicClosure ℝ) (G := A.sc) p hp.2 σ
    have hn := ξ.naturality a (𝟙 _) (galArrow σ)
    rw [Category.comp_id, hv] at hn
    exact hn
  have hζ : ζ.toFun a (a ≫ galArrow σ) = A.project (a ≫ p σ) :=
    congrArg A.project hξ
  rw [U.transition a (a ≫ galArrow σ), hζ, MulAut.conj_apply]
  group

end PureChart

theorem realPureChart : RealPureChartStatement := by
  let : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩
  let : FiniteDimensional ℝ (AlgebraicClosure ℝ) :=
    (IsAlgClosure.equiv ℝ ℂ (AlgebraicClosure ℝ)).toLinearEquiv.finiteDimensional
  let : IsGalois ℝ (AlgebraicClosure ℝ) := IsAlgClosure.isGalois _ _
  intro A p hp
  exact PureChart.ofCocycle p hp

end Langlands.Endoscopy.MW
