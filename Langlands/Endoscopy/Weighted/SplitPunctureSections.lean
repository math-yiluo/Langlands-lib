import Langlands.Endoscopy.Weighted.CurveDiscSections
import Langlands.Endoscopy.Weighted.DiscSeriesProduct
import Langlands.Ngo.Hitchin.GeometricPuncture
import Langlands.Ngo.Hitchin.DiscLoopFactors

/-! # Geometric disc and puncture sections at arbitrary closed places -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.CurveFrame
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc
open CategoryTheory.MonoidalCategory
open scoped HiggsPair
attribute [local instance] TwistBaseChange.action

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

section Split
variable {R : Type u} [CommRing R] {I : Type u} [Finite I] {Ω : Type u} [Field Ω]
    (e : R ≃+* (I → Ω))

include e in
private theorem exists_puncture_split :
    Nonempty (LaurentSeries R ≃+* (I → LaurentSeries Ω)) := by
  let _ := Fintype.ofFinite I
  let n := Fintype.card I
  let r : R ≃+* (Fin n → Ω) := e.trans (RingEquiv.piCongrLeft (fun _ => Ω) (Fintype.equivFin I))
  let _ : Algebra Ω R := (r.symm.toRingHom.comp (algebraMap Ω (Fin n → Ω))).toAlgebra
  let c : CommAlgCat.{u} (CommRingCat.of Ω) := CommAlgCat.of Ω R
  let d : CommAlgCat.{u} (CommRingCat.of Ω) := CommAlgCat.of Ω Ω
  let h : c ≃ₐ[CommRingCat.of Ω] (Fin n → d) :=
    { __ := r
      commutes' := fun x => r.apply_symm_apply (algebraMap Ω (Fin n → Ω) x) }
  let f : LaurentSeries R →+* (Fin n → LaurentSeries Ω) :=
    RingHom.pi fun i => Loop.laurentMap (CyclicDisc.proj h i)
  exact ⟨(RingEquiv.ofBijective f (CyclicDisc.punctured_bijective h)).trans
    (RingEquiv.piCongrLeft (fun _ => LaurentSeries Ω) (Fintype.equivFin I).symm)⟩

variable [IsAlgClosed Ω]

include e in
/-- Sections on Laurent series branches combine to a section on the entire
punctured disc when the group is a torus over every such branch. -/
theorem splitPunctureSection {H : GroupScheme (Spec (.of (LaurentSeries R)))}
    (ht : ∀ d : Spec (.of (LaurentSeries Ω)) ⟶ Spec (.of (LaurentSeries R)),
      IsTorus ((baseChange d).obj H)) (F : FppfTorsor H) : Nonempty (𝟙_ _ ⟶ F.X) := by
  obtain ⟨r⟩ := exists_puncture_split e
  let t := asIso (sigmaSpec (fun _ : I => CommRingCat.of (LaurentSeries Ω))) ≪≫
    Scheme.Spec.mapIso r.toCommRingCatIso.op
  let d (i : I) := Sigma.ι (fun _ : I => Spec (.of (LaurentSeries Ω))) i ≫ t.hom
  let p (i : I) := ((Over.mapPullbackAdj (d i)).homEquiv (Over.mk (𝟙 _)) F.X).symm
    (punctureSection Ω (ht (d i)) (F.pullback (d i)))
  have hp : Sigma.desc (fun i => (p i).left) ≫ F.X.hom = t.hom := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc]
    exact (Over.w (p i)).trans (Category.id_comp (d i))
  exact ⟨Over.homMk (t.inv ≫ Sigma.desc (fun i => (p i).left))
    ((Category.assoc _ _ _).trans ((congrArg (t.inv ≫ ·) hp).trans t.inv_hom_id))⟩

end Split

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
    (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
    (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
    (a : Parameter X C (test (coeffs k)))

include hs in
/-- Integral frames on all family discs over the algebraic closure. -/
def closedPlaceReferenceSections {G : GroupScheme X.left} {V : Over X.left}
    [b : ModObj G.X V] (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) (P : HiggsFiber X a χ h)
    [IsAffineHom G.X.hom] [Smooth G.X.hom] : ReferenceSections X (coeffs k) s δ a χ h P := by
  intro i
  let x : Places X := ⟨i.val, hs i⟩
  letI : Algebra k (X.left.residueField x.val) := scalars X x.val
  have := place_finite X x
  let d := FamilyDisc.discMap X i (coeffs k) (δ i)
  let A := familyGroup X G (test (coeffs k))
  have : Smooth A.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom (family X (test (coeffs k))).hom))
  have : IsAffineHom A.X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom
    (family X (test (coeffs k))).hom inferInstance
  let p := (split_section (splitCoeff X x) P.pair.bundle d).some
  exact (Over.mapPullbackAdj d).homEquiv (Over.mk (𝟙 _)) P.pair.bundle.X
    (Over.homMk p.left ((Over.w p).trans (Category.id_comp d).symm))

variable {J : CommGroupScheme C.left} {T : Over X.left} {rs : C.left.Opens} {π : T ⟶ C}
    {P : Over X.left} {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    [Surjective (π.left ∣_ rs)] [Surjective P.hom] (H : RegularTorusChart rs π P J M)
    (hi : Set.range ((away X (coeffs k) s hs).hom ≫ a.left) ⊆ rs)

include H hi in
/-- A regular torus chart gives triviality of centralizer torsors on the
punctured family discs of all closed places in the chosen set. -/
theorem closedPlacePunctureSections : PunctureSections X (coeffs k) s δ a J := by
  intro i F
  let x : Places X := ⟨i.val, hs i⟩
  let : Algebra k (X.left.residueField x.val) := scalars X x.val
  have := place_finite X x
  let b := (punctureAt X (coeffs k) s δ i).hom
  have hb : Set.range (b ≫ a.left) ⊆ rs := by
    unfold b
    rw [← Over.w (punctureOpen X (coeffs k) s δ hs i), Category.assoc]
    rintro _ ⟨y,rfl⟩
    exact hi ⟨_,rfl⟩
  refine splitPunctureSection (splitCoeff X x) (H := (baseChange b).obj (centralizer X J a).toGrp) ?_ F
  intro d
  refine IsTorus.of_iso (Descent.pullbackComparison b d _ rfl _) ?_
  refine IsTorus.of_iso (Descent.pullbackComparison a.left (d ≫ b) _ rfl J.toGrp) (H.isTorusAt _ ?_)
  rintro _ ⟨y,rfl⟩
  exact hb ⟨d y,rfl⟩

end Langlands.Ngo.Hitchin.DiscProduct
