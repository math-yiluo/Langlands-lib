import Langlands.Endoscopy.SimultaneousTransfer.LocalCoordinates
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
variable {F : Type u} [Field F] [TopologicalSpace F]

namespace LeviCoordinates
open private LeviPerturbation.ambientRegular from
  Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation

variable {G M N : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
  {α : G ≅ G} {β : M ≅ M} {γ' : N ≅ N}
  (L : LeviCoordinates α β) (W : LeviCoordinates β γ') (D : LeviCoordinates α γ')

/-- The direct and successive Levi embeddings agree, including their origins. -/
structure Nested : Prop where
  inclusion : D.levi ≫ D.incl = (W.levi ≫ W.incl) ≫ L.levi ≫ L.incl
  point : ∀ p, D.chart.j p = L.chart.j (W.chart.j p)

/-- The full centralizer functor of a strongly regular ambient image lies
in the Levi, on arbitrary test schemes. -/
theorem fixed_le_levi (y : rationalPoints M) (hy : Nonempty (RegularModel α (L.chart.j y))) :
    endomorphismFixedSubgroup (adjointAt α (L.chart.j y)).hom ≤
      SubgroupFunctor.range (L.levi ≫ L.incl) := by
  obtain ⟨R⟩ := hy
  obtain ⟨ψ, hc, he, hp⟩ := L.exists_invariantCocharacter
  have hs : (ψ ≫ L.levi ≫ L.incl) ≫ (adjointAt α (L.chart.j y)).hom =
      ψ ≫ L.levi ≫ L.incl := by
    have hs' : ψ ≫ (adjointAt β y).hom = ψ := by
      rw [adjointAt, Iso.trans_hom, ← Category.assoc, he, hc.comp_innerIso_hom]
    rw [Category.assoc, ← L.leviSquare y, ← Category.assoc, hs']
  have hle := (range_le_endomorphismFixedSubgroup_iff _ _).mpr hs
  have hχ : R.represents.liftOfLE _ hle ≫ R.i = ψ ≫ L.levi ≫ L.incl :=
    R.represents.liftOfLE_comp _ hle
  rw [← R.represents.2, (L.leviRepresents ψ hp).2, ← torusCentralizer_gm_eq_dynamicCentralizer,
    ← hχ]
  intro S x hx
  obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  intro V b t
  let : IsCommMonObj R.Z.X := R.commutative
  rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
  change ((b ≫ a) ≫ R.i.hom.hom) * ((t ≫ (R.represents.liftOfLE _ hle).hom.hom) ≫
    R.i.hom.hom) = ((t ≫ (R.represents.liftOfLE _ hle).hom.hom) ≫ R.i.hom.hom) *
      ((b ≫ a) ≫ R.i.hom.hom)
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

variable {L W D}

/-- Strong regularity at both ends implies strong regularity in the middle. -/
theorem Nested.regular (h : L.Nested W D) (p : D.regular) : p.val ∈ W.regular := by
  apply LeviPerturbation.ambientRegular W p.val
  have hd := D.fixed_le_levi p.val.val p.property
  rw [h.inclusion, h.point] at hd
  let j := L.levi ≫ L.incl
  have : Mono j.hom.hom := L.leviClosed.mono_overHom
  intro V x hx
  rw [mem_endomorphismFixedSubgroup] at hx
  have hm : x ≫ j.hom.hom ∈
      (endomorphismFixedSubgroup (adjointAt α (L.chart.j (W.chart.j p.val.val))).hom).carrier V := by
    rw [mem_endomorphismFixedSubgroup, Category.assoc, ← Grp.comp_hom_hom]
    dsimp only [j]
    rw [← L.leviSquare, Grp.comp_hom_hom, ← Category.assoc, hx]
  obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp (hd V hm)
  refine SubgroupFunctor.mem_range.mpr ⟨a, (cancel_mono j.hom.hom).mp ?_⟩
  rw [Category.assoc, ← Grp.comp_hom_hom]
  exact ha

/-- The intermediate regular point above a common regular point of the direct embedding. -/
def Nested.intermediate (h : L.Nested W D) (p : D.regular) : Regular β :=
  W.ambient ⟨p.val, h.regular p⟩

theorem Nested.upper (h : L.Nested W D) (p : D.regular) :
    h.intermediate p ∈ L.regular := by
  change Nonempty (RegularModel α (L.chart.j (W.chart.j p.val.val)))
  rw [← h.point]
  exact p.property

theorem Nested.ambient (h : L.Nested W D) (p : D.regular) :
    L.ambient ⟨_, h.upper p⟩ = D.ambient p :=
  Subtype.ext (h.point _).symm

end LeviCoordinates

variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero F]

/-- Transitivity of the normalized constant term on source orbital quotients. -/
theorem SourceLevi.constant_nested {X M N : SourceSpace F} (L : SourceLevi X M)
    (W : SourceLevi M N) (D : SourceLevi X N) (h : L.L.Nested W.L D.L)
    (laws : DescentLaws.{u}) (x : X.tests.Q) :
    W.constant laws (L.constant laws x) = D.constant laws x := by
  apply SourceRestriction.eq_of_eval (L := D.L) N.d laws.separation
  intro p
  exact (W.eval laws ⟨_, h.regular p⟩ _).trans ((L.eval laws ⟨_, h.upper p⟩ _).trans
    ((congrArg (fun q => X.tests.eval q x) (h.ambient p)).trans (D.eval laws p x).symm))

/-- Transitivity of stable restriction in compatible auxiliary coordinates. -/
theorem TargetLevi.restrict_nested {Y M V : StableSpace F} (L : TargetLevi Y M)
    (W : TargetLevi M V) (D : TargetLevi Y V) (h : L.W.up.Nested W.W.up D.W.up)
    (laws : DescentLaws.{u}) (x : Y.tests.Q) :
    W.restrict laws (L.restrict laws x) = D.restrict laws x := by
  apply StableRestriction.eq_of_eval D.W V.s V.coherent V.central laws.stableSeparation
  intro p
  exact (W.eval laws ⟨_, h.regular p⟩ _).trans ((L.eval laws ⟨_, h.upper p⟩ _).trans
    ((congrArg (fun q => Y.tests.eval q x) (h.ambient p)).trans (D.eval laws p x).symm))

end Langlands.Endoscopy.SimultaneousTransfer
