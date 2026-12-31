import Langlands.Stabilization.Geometric.Descent.StableFibre
import Langlands.Stabilization.Geometric.Descent.DescendantChangeField
import Langlands.Stabilization.Geometric.Descent.IntegralLevels
import Langlands.Stabilization.Geometric.Descent.LocalClassFibre
import Langlands.Shimura.PEL.HarrisKottwitzAdelicConjugateClasses

/-! # Rational indices in one adelic conjugacy class -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Global
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 3000

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme hiding geometricPoint
open GroupScheme.GaloisPointComparison
open TwistedElliptic (Geom geometricPoint)

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {ζ : q.globalKernel.Character}
    {c : ζ.SS S}

namespace RationalSS

variable {C : Component F} {x y : C.points}

/-- Diagonal extension of rational sections to the full adele ring. -/
def diagonal (C : Component F) : C.points →* AdelicGroupPoints F C.G :=
  (AdelicGroupPoints.rational F C.G).comp (rationalCoeffEquiv F C.G).toMonoidHom

theorem diagonal_conj_iff : IsConj (diagonal C x) (diagonal C y) ↔ IsConjAdelic x y := by
  have he (a : C.points) : diagonal C a = toUnit _ ≫ a := by
    apply Over.OverMorphism.ext
    change Spec.algebraMap F (Adeles F) ≫ (rationalCoeffEquiv F C.G a).left = Spec.algebraMap F (Adeles F) ≫ a.left
    rw [rationalCoeffEquiv_left]
  rw [he, he]
  rfl

theorem geometric_conj_iff : IsConj (geometricPoint x) (geometricPoint y) ↔
    IsConjOnCover (Over.mk (baseMap F (AlgebraicClosure F))) x y := by
  have he (a : C.points) : toUnit (Over.mk (baseMap F (AlgebraicClosure F))) ≫ a = geometricPoint a := by
    apply Over.OverMorphism.ext
    change baseMap F (AlgebraicClosure F) ≫ a.left =
      baseMap F (AlgebraicClosure F) ≫ (rationalCoeffEquiv F C.G a).left
    rw [rationalCoeffEquiv_left]
  unfold IsConjOnCover
  rw [he, he, isConj_iff]
  constructor
  · rintro ⟨g, rfl'⟩
    exact ⟨g⁻¹, by rwa [inv_inv, eq_comm]⟩
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹, by rwa [inv_inv, eq_comm]⟩

theorem semisimple_of_geometric (hx : C.Semisimple x)
    (h : IsConj (geometricPoint x) (geometricPoint y)) : C.Semisimple y := by
  let L := AlgebraicClosure F
  have hs := semisimple_rationalExtend L C.reductive x ((C.semisimple_iff x).mp hx)
  have hc : IsConj (rationalExtend F L C.G x) (rationalExtend F L C.G y) :=
    (baseChangeCoeffEquiv F L C.G).symm.toMonoidHom.map_isConj h
  have hy : SemisimplePoint.IsSemisimple (rationalExtend F L C.G y) := by
    obtain ⟨g, hg⟩ := isConj_iff.mp hc
    rw [← hg]
    exact SemisimplePoint.conj hs g
  intro n ρ
  have ht := hy n (ρ.baseChange (baseMap F L))
  rw [RationalCharacterSeparation.rationalExtend_eq_geometricRationalPointHom,
    geometricRationalPointHom_apply, ρ.rationalMatrix_baseChange_geometricRationalPoint] at ht
  exact ht

theorem local_conj {i : Q.Index} {s t : (Q.component i).points}
    (h : IsConj (diagonal (Q.component i) s) (diagonal (Q.component i) t)) :
    IsConj (Q.rationalAt S i s) (Q.rationalAt S i t) := by
  let l := fun v : S => (Q.localization v.val).component i
  let r : AdelicGroupPoints F (Q.component i).G →* Q.ComponentPoints S (Q.indices S i) :=
    MonoidHom.pi fun v => (l v).fromPlacePoints.comp (AdelicGroupPoints.atPlace F _ v.val).toMonoidHom
  have he (a : (Q.component i).points) : r (diagonal (Q.component i) a) = Q.rationalAt S i a := by
    funext v
    change (l v).fromPlacePoints (AdelicGroupPoints.atPlace F _ v.val (diagonal _ a)) =
      (l v).onPoints a
    rw [← show (l v).toPlacePoints ((l v).onPoints a) =
      AdelicGroupPoints.atPlace F _ v.val (diagonal _ a) from (l v).toPlacePoints_onPoints a,
      ComponentLocalization.fromPlacePoints_toPlacePoints]
  rw [← he, ← he]
  exact r.map_isConj h

/-- Conjugacy at just one infinite place suffices for the geometric test. -/
theorem geometric_of_diagonal {i : Q.Index} {s t : (Q.component i).points}
    (h : IsConj (diagonal (Q.component i) s) (diagonal (Q.component i) t)) :
    IsConj (geometricPoint s) (geometricPoint t) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  let v : Place F := Sum.inl w
  let V : Finset (Place F) := {v}
  let a : V := ⟨v, Finset.mem_singleton_self _⟩
  let ev := Pi.evalMonoidHom
    (fun z : V => ((Q.localGroup z.val).component (Q.indices V i z)).points) a
  exact geometric_conjugacy_of_local ((Q.localization v).component i)
    (stableConjugate_of_isConj ((Q.localGroup v).component (Q.indices V i a)).reductive
      (ev.map_isConj (local_conj (Q := Q) (S := V) (i := i) h))).geometric

end RationalSS

namespace RationalFibre

/-- The adelic conjugacy class with the component retained. -/
def adelicClass (d : RationalFibre q c) : Σ i, ConjClasses (AdelicGroupPoints F (Q.component i).G) :=
  ⟨d.val.1, ConjClasses.mk (RationalSS.diagonal _ d.val.2.rep)⟩

/-- All rational indices of the given adelic class, before testing the weight. -/
abbrev AdelicBlock (d : RationalFibre q c) := {e : RationalFibre q c // e.adelicClass = d.adelicClass}

variable (d : RationalFibre q c)

/-- Place a rational section from the adelic orbit into the original localization fibre. -/
def adelicOfPoint (y : (Q.component d.val.1).points) (hy : IsConjAdelic d.val.2.rep y) :
    d.AdelicBlock := by
  have ha := RationalSS.diagonal_conj_iff (C := Q.component d.val.1) |>.mpr hy
  have hs := RationalSS.semisimple_of_geometric d.val.2.semisimple
    (RationalSS.geometric_of_diagonal (Q := Q) (i := d.val.1) ha)
  let b := RationalSS.ofPoint y hs
  have hloc : localize Q S ⟨d.val.1, b⟩ = localize Q S d.val := by
    refine congrArg (Sigma.mk (Q.indices S d.val.1)) ?_
    exact ((localizeClass_eq_iff S d.val.1 d.val.2 (Q.rationalAt S d.val.1 y)).mpr
      (RationalSS.local_conj (Q := Q) (i := d.val.1) ha)).symm
  refine ⟨⟨⟨d.val.1, b⟩, hloc.trans d.property⟩, ?_⟩
  refine congrArg (Sigma.mk d.val.1) ?_
  change ConjClasses.mk (RationalSS.diagonal _ b.rep) = _
  have hb : IsConj b.rep y := ConjClasses.mk_eq_mk_iff_isConj.mp b.mk_rep
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr
    (((RationalSS.diagonal _).map_isConj hb).trans ha.symm)

theorem adelicOfPoint_eq_iff {x y : (Q.component d.val.1).points}
    {hx : IsConjAdelic d.val.2.rep x} {hy : IsConjAdelic d.val.2.rep y} :
    d.adelicOfPoint x hx = d.adelicOfPoint y hy ↔ IsConj x y := by
  rw [Subtype.ext_iff, Subtype.ext_iff]
  rw [← ConjClasses.mk_eq_mk_iff_isConj]
  exact ⟨fun h => congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2),
    fun h => congrArg (Sigma.mk d.val.1) (Subtype.ext h)⟩

/-- The rational quotient of the adelic orbit maps into the fibre by forgetting
the geometric and adelic conjugacy tests. -/
def fromAdelic : AdelicallyConjugateClasses (F := F) (G := (Q.component d.val.1).G)
    d.val.2.rep → d.AdelicBlock :=
  Quotient.lift (fun y => d.adelicOfPoint y.val y.property.2)
    (fun _ _ h => (d.adelicOfPoint_eq_iff).mpr h)

theorem fromAdelic_bijective : Function.Bijective d.fromAdelic := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b h
    exact Quotient.sound ((d.adelicOfPoint_eq_iff
      (hx := a.property.2) (hy := b.property.2)).mp h)
  · rintro ⟨⟨⟨j, b⟩, hj⟩, he⟩
    have hi : j = d.val.1 := congrArg Sigma.fst he
    subst j
    have hb : IsConj (RationalSS.diagonal _ d.val.2.rep) (RationalSS.diagonal _ b.rep) := by
      exact ConjClasses.mk_eq_mk_iff_isConj.mp (eq_of_heq (Sigma.mk.inj he.symm).2)
    have hg := RationalSS.geometric_of_diagonal (Q := Q) (i := d.val.1) hb
    refine ⟨Quotient.mk _ ⟨b.rep, RationalSS.geometric_conj_iff.mp hg,
      RationalSS.diagonal_conj_iff.mp hb⟩, ?_⟩
    exact Subtype.ext (Subtype.ext (congrArg (Sigma.mk d.val.1) (Subtype.ext b.mk_rep)))

/-- Identification of a block with the rational classes in the adelic and
geometric orbit of its anchor. -/
def adelicBlockEquiv : AdelicallyConjugateClasses (F := F) (G := (Q.component d.val.1).G)
    d.val.2.rep ≃ d.AdelicBlock :=
  Equiv.ofBijective d.fromAdelic d.fromAdelic_bijective

@[simp] theorem adelicBlockEquiv_mk (y : (Q.component d.val.1).points)
    (hg : IsConjOnCover (Over.mk (baseMap F (AlgebraicClosure F))) d.val.2.rep y)
    (ha : IsConjAdelic d.val.2.rep y) :
    d.adelicBlockEquiv (Quotient.mk _ ⟨y, hg, ha⟩) = d.adelicOfPoint y ha := rfl

end RationalFibre
end Langlands.Stabilization.Geometric.Descent
