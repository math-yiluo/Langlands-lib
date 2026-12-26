import Langlands.Endoscopy.Weighted.FacetFixerVolume
import Langlands.Endoscopy.Weighted.FacetHeightLawInputs
import Langlands.Endoscopy.Weighted.FacetSpecial
import Langlands.Endoscopy.Weighted.FacetApartmentRestriction
import Langlands.Endoscopy.Weighted.FacetFixerOpenCompact
import Langlands.Endoscopy.Weighted.FacetFiniteGradeProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.DoubleCosetMeasure

/-! # Volumes of full fixers from grade kernels and images -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj RationalLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

section Generic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- An open subgroup has finite index in a compact subgroup. -/
private theorem relIndex_ne_zero_of_open_of_compact {H K : Subgroup G}
    (hH : IsOpen (H : Set G)) (hK : IsCompact (K : Set G)) : H.relIndex K ≠ 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have := Subgroup.quotient_finite_of_isOpen (H.subgroupOf K) (Subgroup.subgroupOf_isOpen K H hH)
  have : (H.subgroupOf K).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.FiniteIndex.index_ne_zero

variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Two Haar measures are proportional on open sets. -/
private theorem measureReal_eq_mul_of_isOpen (mu nu : Measure G) [mu.IsHaarMeasure]
    [nu.IsHaarMeasure] {s : Set G} (hs : IsOpen s) :
    mu.real s = (Measure.haarScalarFactor mu nu : ℝ) * nu.real s := by
  rw [measureReal_def, measureReal_def, Measure.measure_isHaarMeasure_eq_smul_of_isOpen mu nu hs,
    ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul]

end Generic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private local instance pt {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    MeasurableSpace (rationalPoints G) := borel _
private local instance bs {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    BorelSpace (rationalPoints G) := ⟨rfl⟩
private local instance tg {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance lc {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] : LocallyCompactSpace (rationalPoints G) :=
  rationalPoint_locallyCompactSpace F G

/-- **Grade kernels are open.** For a realized normalized chart over a nonarchimedean local
field, the grade kernel at every position, the subgroup of the full fixer acting trivially on
all common grades, is open in the rational points. This single-field statement is not in
Waldspurger 2009; it makes the index of the grade kernel in the compact full fixer finite and
the grade kernel measurable, so that masses of full fixers are computed by indices. -/
def GradeKernelOpenStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {z : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → ∀ (hr : C.Realizes t) (f : C.Coordinates) (hz : t.Position z),
      IsOpen (f.gradeKernel (fun d => hr.leading_range d hz f) : Set (rationalPoints C.G))

/-- **Images of full fixers in the permutations of the grades.** For two realized normalized
charts over nonarchimedean local fields with the same residue field, realizing the same
transport and containing maximal split tori, the images of the full fixers of a position in the
permutations of all common grades have the same number of elements. The position is any
rational point satisfying the root equations of `t.Position`, with no condition on
denominators. This is not a statement of Waldspurger 2009. It is the comparison of the finite
factor when the mass of a full fixer is written as an index times the mass of the grade kernel;
in §4.1 the mass of `G_{d,v}` for `v` in `V_d^{(p)}` is `|Ḡ_{d,v}| q^{-dim Ḡ_{d,v}/2}`, with
`Ḡ_{d,v}` the reductive quotient over the residue field. -/
def FixerImageCardStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {C : Chart R P} {C' : Chart R P'} {w : Words W} {t : Transport R k}
    {z : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C'.NormalizedBy w → ∀ (hr : C.Realizes t) (hr' : C'.Realizes t),
    C.MaxApartment → C'.MaxApartment →
    ∀ (f : C.Coordinates) (f' : C'.Coordinates) (hz : t.Position z),
      Nat.card (f.gradePerm (fun d => hr.leading_range d hz f)).range =
        Nat.card (f'.gradePerm (fun d => hr'.leading_range d hz f')).range

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k}

namespace Chart.Coordinates

variable (f : C.Coordinates) {z : ToralPoint D ℚ} (h : ∀ d, (f.leading z d).range = t.grade z d)

theorem gradeKernel_le : f.gradeKernel h ≤ C.fixer z :=
  Subgroup.map_subtype_le _

/-- The index of the grade kernel in the full fixer is the number of elements of the image of
the full fixer in the permutations of the grades. -/
theorem relIndex_gradeKernel :
    (f.gradeKernel h).relIndex (C.fixer z) = Nat.card (f.gradePerm h).range := by
  rw [Subgroup.relIndex, gradeKernel, Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective (C.fixer z).subtype_injective, Subgroup.index_ker]

/-- An open grade kernel in a compact full fixer has finite index, so the image of the full
fixer in the permutations of the grades is finite and nonempty. -/
theorem card_range_ne_zero (hK : IsOpen (f.gradeKernel h : Set (rationalPoints C.G)))
    (hc : IsCompact (C.fixer z : Set (rationalPoints C.G))) :
    Nat.card (f.gradePerm h).range ≠ 0 := by
  rw [← f.relIndex_gradeKernel h]
  exact relIndex_ne_zero_of_open_of_compact hK hc

/-- The mass of the full fixer is the number of elements of its image in the permutations of
the grades times the mass of the grade kernel, when the grade kernel is open and the full fixer
compact. -/
theorem measureReal_fixer (mu : Measure (rationalPoints C.G)) [mu.IsMulLeftInvariant]
    (hK : IsOpen (f.gradeKernel h : Set (rationalPoints C.G)))
    (hc : IsCompact (C.fixer z : Set (rationalPoints C.G))) :
    mu.real (C.fixer z : Set (rationalPoints C.G)) =
      Nat.card (f.gradePerm h).range * mu.real (f.gradeKernel h : Set (rationalPoints C.G)) := by
  have e := HarishChandraSchwartz.measure_eq_relIndex_mul mu (f.gradeKernel_le h)
    hK.measurableSet (relIndex_ne_zero_of_open_of_compact hK hc)
  rw [measureReal_def, e, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def,
    f.relIndex_gradeKernel h]

end Chart.Coordinates

/-- In one field, `GradeKernelVolumeStatement` and `GradeKernelOpenStatement` compute the mass
of the full fixer of `v`, for the Haar measure giving the full fixer of `v₀` mass one, from the
numbers of elements of the images of the full fixers of `v` and `v₀` in the permutations of the
grades and the sizes of the grades of depth zero. A base at some position `s` is used only to
apply `GradeKernelVolumeStatement`. -/
theorem fixer_volume_mul (hK : GradeKernelVolumeStatement.{i,x,y,r,u})
    (hO : GradeKernelOpenStatement.{i,x,y,r,u}) {w : Words W} {v₀ v s : ToralPoint D ℚ}
    {N : ℕ} (hp : WaldspurgerGood N (ringChar k)) (hn : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy w) (hc : C.Realizes t) (hs : t.Position s) (G₀ : C.Base s)
    (f : C.Coordinates) (h₀ : t.Position v₀) (hv : t.Position v)
    (M₀ : IntegralModel ↥𝒪[F] F C.G) (hM : ∀ g, g ∈ M₀.integralPoints ↔ C.Fixes v₀ g) :
    (RationalLie.groupHaar M₀).real {g | C.Fixes v g} *
        (Nat.card (f.gradePerm (fun d => hc.leading_range d h₀ f)).range *
          Real.sqrt (Nat.card (t.grade v 0))) =
      Nat.card (f.gradePerm (fun d => hc.leading_range d hv f)).range *
        Real.sqrt (Nat.card (t.grade v₀ 0)) := by
  set mu := RationalLie.groupHaar M₀
  set nu := RationalLie.groupHaar G₀.model
  have tv := fullFixerTopology hp hn hw hc hv
  have t₀ := fullFixerTopology hp hn hw hc h₀
  have ov := hO hp hn hw hc f hv
  have o₀ := hO hp hn hw hc f h₀
  have ev := f.measureReal_fixer (fun d => hc.leading_range d hv f) mu ov tv.2
  have e₀ := f.measureReal_fixer (fun d => hc.leading_range d h₀ f) mu o₀ t₀.2
  have one : mu.real (C.fixer v₀ : Set (rationalPoints C.G)) = 1 := by
    have hs₀ : (C.fixer v₀ : Set (rationalPoints C.G)) = M₀.integralPoints :=
      Set.ext fun g => (hM g).symm
    rw [hs₀, measureReal_def, RationalLie.groupHaar_self, ENNReal.toReal_one]
  have gk := hK hp hn hw hc hs G₀ f hv h₀
  unfold Chart.Base.gradeKernelVolume at gk
  have sv := measureReal_eq_mul_of_isOpen mu nu ov
  have s₀ := measureReal_eq_mul_of_isOpen mu nu o₀
  change mu.real (C.fixer v : Set (rationalPoints C.G)) * _ = _
  rw [ev]
  rw [one] at e₀
  linear_combination (Nat.card (f.gradePerm (fun d => hc.leading_range d hv f)).range *
      Real.sqrt (Nat.card (t.grade v 0)) *
      Nat.card (f.gradePerm (fun d => hc.leading_range d h₀ f)).range) * sv +
    (Nat.card (f.gradePerm (fun d => hc.leading_range d hv f)).range *
      Nat.card (f.gradePerm (fun d => hc.leading_range d h₀ f)).range *
      (Measure.haarScalarFactor mu nu : ℝ)) * gk -
    (Nat.card (f.gradePerm (fun d => hc.leading_range d hv f)).range *
      Nat.card (f.gradePerm (fun d => hc.leading_range d h₀ f)).range *
      Real.sqrt (Nat.card (t.grade v₀ 0))) * s₀ -
    (Nat.card (f.gradePerm (fun d => hc.leading_range d hv f)).range *
      Real.sqrt (Nat.card (t.grade v₀ 0))) * e₀

/-- **Volumes of full fixers from grade kernels.** Under the hypotheses of
`FixerVolumeStatement`, and when both charts contain maximal split tori, the masses of the full
fixers of `v` agree over the two fields, given `GradeKernelVolumeStatement` and
`GradeKernelOpenStatement` in both fields, `FixerImageCardStatement`, and
`FacetSpecialStatement` for the bases used to apply `GradeKernelVolumeStatement`. -/
theorem fixerVolume_of_gradeKernels
    (hK : GradeKernelVolumeStatement.{i,x,y,r,u}) (hK' : GradeKernelVolumeStatement.{i,x,y,r,u'})
    (hO : GradeKernelOpenStatement.{i,x,y,r,u}) (hO' : GradeKernelOpenStatement.{i,x,y,r,u'})
    (hI : FixerImageCardStatement.{i,x,y,r,u,u'}) (hS : FacetSpecialStatement.{i,x,y,r,u,u'})
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
    {P' : TameGrading B'} {C' : Chart R P'} {w : Words W} {v₀ v : ToralPoint D ℚ} {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hn : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy w) (hw' : C'.NormalizedBy w) (hc : C.Realizes t) (hc' : C'.Realizes t)
    (ha : C.MaxApartment) (ha' : C'.MaxApartment) (h₀ : t.Position v₀) (hv : t.Position v)
    (M₀ : IntegralModel ↥𝒪[F] F C.G) (M₀' : IntegralModel ↥𝒪[F'] F' C'.G)
    (hM : ∀ g, g ∈ M₀.integralPoints ↔ C.Fixes v₀ g)
    (hM' : ∀ g, g ∈ M₀'.integralPoints ↔ C'.Fixes v₀ g) :
    (RationalLie.groupHaar M₀).real {g | C.Fixes v g} =
      (RationalLie.groupHaar M₀').real {g | C'.Fixes v g} := by
  obtain ⟨s, hs, ⟨G₀⟩, ⟨G₀'⟩⟩ := hS hp hn w t hw hw' hc hc' ha ha'
  have e := fixer_volume_mul hK hO hp hn hw hc hs.1 G₀ hc.coordinates h₀ hv M₀ hM
  have e' := fixer_volume_mul hK' hO' hp hn hw' hc' hs.1 G₀' hc'.coordinates h₀ hv M₀' hM'
  rw [hI hp hn hw hw' hc hc' ha ha' hc.coordinates hc'.coordinates h₀,
    hI hp hn hw hw' hc hc' ha ha' hc.coordinates hc'.coordinates hv] at e
  have hn₀ := hc'.coordinates.card_range_ne_zero (fun d => hc'.leading_range d h₀ hc'.coordinates)
    (hO' hp hn hw' hc' hc'.coordinates h₀) (fullFixerTopology hp hn hw' hc' h₀).2
  have : Finite (t.grade v 0) := finiteGrade t v 0
  have hg : Nat.card (t.grade v 0) ≠ 0 := Nat.card_pos.ne'
  refine mul_right_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hn₀) ?_) (e.trans e'.symm)
  exact Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hg))

/-- `LeviMassStatement` follows from `GradeKernelVolumeStatement` and `GradeKernelOpenStatement`
in both fields, `FixerImageCardStatement` and `FacetSpecialStatement` for the two Levi charts,
`LeviFixesStatement` over both fields and `SubsystemTransportStatement` over both fields. The
Levi charts contain maximal split tori because the charts of the inherited data have bases. -/
theorem leviMass_of_gradeKernels
    (hK : GradeKernelVolumeStatement.{i,x,y,r,u}) (hK' : GradeKernelVolumeStatement.{i,x,y,r,u'})
    (hO : GradeKernelOpenStatement.{i,x,y,r,u}) (hO' : GradeKernelOpenStatement.{i,x,y,r,u'})
    (hI : FixerImageCardStatement.{i,x,y,r,u,u'}) (hS : FacetSpecialStatement.{i,x,y,r,u,u'})
    (hF : LeviFixesStatement.{i,x,y,r,u,w}) (hF' : LeviFixesStatement.{i,x,y,r,u',w})
    (hT : SubsystemTransportStatement.{i,x,y,r,u})
    (hT' : SubsystemTransportStatement.{i,x,y,r,u'}) :
    LeviMassStatement.{i,x,y,r,u,u',w} := by
  intro D I R S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v N
    hp hr he h₀ hv Y Y' Z U U' J J'
  obtain ⟨s, hs, hL⟩ := hT Y.realizes J.restricts
  obtain ⟨s', hs', hL'⟩ := hT' Y'.realizes J'.restricts
  obtain rfl := hs.unique hs'
  rw [J.leviMass_one_eq_of_fixes U (hF hp hr he h₀ hv J),
    J'.leviMass_one_eq_of_fixes U' (hF' hp hr he h₀ hv J')]
  exact fixerVolume_of_gradeKernels hK hK' hO hO' hI hS hp hr
    (Y.words.restrict J.restricts) (Y'.words.restrict J'.restricts) hL hL'
    (J.restricts.maxApartment Y.base.special.maxApartment)
    (J'.restricts.maxApartment Y'.base.special.maxApartment)
    (hs.position h₀) (hs.position hv) J.model J'.model
    (J.mem_model_iff (hF hp hr he h₀ h₀ J)) (J'.mem_model_iff (hF' hp hr he h₀ h₀ J'))

end Langlands.Endoscopy.Weighted.Facet
