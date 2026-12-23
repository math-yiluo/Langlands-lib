import Langlands.Ngo.Nonstandard.SupportProjector

/-! # Generic support rows on a pointed chart -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj ENat DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

attribute [local instance 30000] adicDerived

section Retracts
variable {E : Type*} [Category* E] [HasZeroMorphisms E] {A B T : E} {P : E → Prop}

/-- A simple retract selected by the projector is a retract of the image. -/
theorem ProjectsSimples.retract {s : Retract B A} (hs : ProjectsSimples P (s.r ≫ s.i))
    [Simple T] (r : Retract T A) (ht : P T) : Nonempty (Retract T B) := by
  exact ⟨⟨r.i ≫ s.r, s.i ≫ r.r, by
    rw [Category.assoc, ← Category.assoc s.r, ← Category.assoc, (hs _ inferInstance r.i).1 ht,
      r.retract]⟩⟩

/-- Every simple subobject of the image passes the projector test. -/
theorem ProjectsSimples.of_mono {s : Retract B A} (hs : ProjectsSimples P (s.r ≫ s.i))
    [Simple T] (i : T ⟶ B) [Mono i] : P T := by
  by_contra hn
  have eq := (hs _ inferInstance (i ≫ s.i)).2 hn
  rw [Category.assoc, ← Category.assoc s.i, s.retract, Category.id_comp] at eq
  exact Simple.not_isZero T (IsZero.of_mono_eq_zero _ eq)

end Retracts

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U B Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {h : HasMiddleCut ℓ X 0} {A C : Db ℓ X} {Z : Set X} {S : ℤ → Heart ℓ X}
    {s : ∀ n, Retract (S n) ((perverseCohomology ℓ X h n).obj C)} {n : ℤ} {T : Heart ℓ X}

/-- Splitting inclusions and simple quotients in the original degrees
splits the simple factors of any subobject of a degree. -/
theorem retract_of_supportFactor (degrees : SplitPerverseDegrees ℓ h A)
    {D : Heart ℓ X} (r : Retract D ((perverseCohomology ℓ X h n).obj A))
    (ht : IsSupportFactor ℓ T D) : Nonempty (Retract T D) := by
  obtain ⟨hT, L, i, p, hi, hp⟩ := ht
  obtain ⟨hr, hq⟩ := degrees n L T (i ≫ r.i) p inferInstance hp hT
  exact ⟨⟨section_ p ≫ i, r.i ≫ retraction (i ≫ r.i) ≫ p, by
    rw [Category.assoc, ← Category.assoc i, ← Category.assoc (i ≫ r.i), IsSplitMono.id,
      Category.id_comp, IsSplitEpi.id]⟩⟩

namespace IsSupportSummand

/-- A simple factor of the chosen support in the ambient degree survives
in the support summand as a retract. -/
theorem retract (hs : IsSupportSummand h C Z S s)
    (degrees : SplitPerverseDegrees ℓ h A) (r : Retract C A)
    (ht : IsSupportFactor ℓ T ((perverseCohomology ℓ X h n).obj C))
    (he : closedSupport ℓ T.obj = Z) : Nonempty (Retract T (S n)) := by
  let := ht.1
  obtain ⟨t⟩ := retract_of_supportFactor degrees (r.map (perverseCohomology ℓ X h n)) ht
  exact (hs n).retract t he

/-- Exact membership, in every degree and for every simple constituent. -/
theorem factor_iff (hs : IsSupportSummand h C Z S s)
    (degrees : SplitPerverseDegrees ℓ h A) (r : Retract C A) :
    IsSupportFactor ℓ T (S n) ↔ IsSupportFactor ℓ T ((perverseCohomology ℓ X h n).obj C) ∧
      closedSupport ℓ T.obj = Z := by
  constructor
  · intro ht
    let := ht.1
    obtain ⟨t⟩ := retract_of_supportFactor degrees
      ((s n).trans (r.map (perverseCohomology ℓ X h n))) ht
    exact ⟨⟨ht.1, T, t.i ≫ (s n).i, 𝟙 _, inferInstance, inferInstance⟩, (hs n).of_mono t.i⟩
  · rintro ⟨ht, he⟩
    obtain ⟨t⟩ := hs.retract degrees r ht he
    exact ⟨ht.1, T, t.i, 𝟙 _, inferInstance, inferInstance⟩

/-- The chosen summands give the support pieces required in the filtration. -/
theorem pieces (hs : IsSupportSummand h C Z S s) (len : LengthInduction (Heart ℓ X))
    (degrees : SplitPerverseDegrees ℓ h A) (r : Retract C A) : SupportPieces ℓ h C Z S := by
  let : Abelian (Heart ℓ X) := (middleTStructure ℓ X h).abelianHeartFullSubcategory
  refine ⟨fun n => ⟨s n⟩, fun n => ⟨?_, ?_⟩⟩
  · rintro ⟨T, ht, _⟩ hz
    let := ht.1
    obtain ⟨t⟩ := retract_of_supportFactor degrees
      ((s n).trans (r.map (perverseCohomology ℓ X h n))) ht
    exact Simple.not_isZero T (IsZero.of_mono_eq_zero t.i (hz.eq_zero_of_tgt _))
  · intro hn
    by_contra hno
    apply hn
    apply (IsZero.iff_id_eq_zero _).mpr
    apply ((splitSubobjects_of_degrees len degrees r n).of_mono (s n).i).hom_ext len
    intro T ht i
    rw [Category.comp_id, comp_zero]
    by_contra hi
    let : Simple T := ht
    have := mono_of_nonzero_from_simple hi
    exact hno ⟨T, ⟨ht, T, i, 𝟙 _, inferInstance, inferInstance⟩, (hs n).of_mono i⟩

variable {K : Type u} [Field K]

/-- The ordinary degree minus the support dimension at the generic point
gives a nonzero row, as soon as the support occurs in any perverse degree. -/
theorem nontrivial_row (hs : IsSupportSummand h C Z S s)
    (degrees : SplitPerverseDegrees ℓ h A) (r : Retract C A)
    [IrreducibleSpace X] (geom : SupportGeometryStatement.{u}) (hK : IsFiniteOrGeometric K)
    (hne : ringChar K ≠ ℓ) (a : X ⟶ Spec (.of K)) [LocallyOfFiniteType a] [QuasiCompact a]
    {b : ℕ} (hdim : topologicalKrullDim X = (b : ℕ∞)) (occ : (supportOccurrences ℓ h C Z).Nonempty)
    {x : X} (hx : IsGenericPoint x Z) {z : ℕ} (hz : topologicalKrullDim Z = (z : ℕ∞)) :
    Nontrivial (supportRow ℓ S x (-(z : ℤ))) := by
  obtain ⟨n, T, ht, he⟩ := occ
  let := ht.1
  obtain ⟨t⟩ := hs.retract degrees r ht he
  obtain ⟨z', hdim', _, hgen⟩ := geom K hK ℓ hne X a b hdim T
  have heq : z = z' := by
    rw [← he] at hz
    exact_mod_cast (WithBot.coe_injective (hz.symm.trans hdim'))
  subst z'
  have hT := (hgen T ht.1 rfl).2 x (he.symm ▸ hx)
  let D := fun m : ℤ => ((stalk ℓ X x (-(z : ℤ))).obj (S m).obj : Type (u+1))
  have : Nontrivial (D n) := by
    refine not_subsingleton_iff_nontrivial.mp fun hz => hT ?_
    let u := (t.map (heart ℓ X).ι).map (stalk ℓ X x (-(z : ℤ)))
    exact IsZero.of_mono_eq_zero u.i ((ModuleCat.isZero_iff_subsingleton.mpr hz).eq_zero_of_tgt _)
  exact (DirectSum.of_injective (β := D) n).nontrivial

end IsSupportSummand

/-- The geometric data for the distinguished rows, before putting the
exterior actions on them. -/
def GenericRows (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) (j : U ⟶ X)
    (x : meetingSupports h C j → X) (z : meetingSupports h C j → ℕ)
    (D : meetingSupports h C j → ℤ → Heart ℓ X) : Prop :=
  ∀ i, IsGenericPoint (x i) i.val ∧ (∃ u, IsSupportSummand h C i.val (D i) u) ∧
    SupportPieces ℓ h C i.val (D i) ∧ Nontrivial (supportRow ℓ (D i) (x i) (-(z i : ℤ)))

/-- Choose the parameters and the support summands simultaneously on a
pointed chart. The nonvanishing is deduced from support geometry. -/
theorem exists_genericRows {K : Type u} [Field K] {j : U ⟶ X}
    [IsOpenImmersion j] [IrreducibleSpace X] {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y}
    (r : X ⟶ B) (loci : HasDeltaLoci B (fun b => deltaAtPoint Y Δ (p b)))
    (geom : SupportGeometryStatement.{u}) (hK : IsFiniteOrGeometric K)
    (hne : ringChar K ≠ ℓ) (a : X ⟶ Spec (.of K)) [LocallyOfFiniteType a] [QuasiCompact a]
    {b : ℕ} (hdim : topologicalKrullDim X = (b : ℕ∞))
    (degrees : SplitPerverseDegrees ℓ h A) (c : Retract C A) :
    ∃ x z δ D, SupportParameters h C p Δ r j x z δ ∧ GenericRows h C j x z D := by
  have len := finiteLength K hK ℓ hne X a
  obtain ⟨x, z, δ, hp, hx⟩ := exists_supportParameters (j := j) h C r loci geom hK hne a hdim
  obtain ⟨F, u, hu⟩ := exists_supportSummands len degrees c
  refine ⟨x, z, δ, fun i => F i.val, hp, fun i => ⟨hx i, ⟨_, hu i.val⟩,
    (hu i.val).pieces len degrees c, ?_⟩⟩
  exact (hu i.val).nontrivial_row degrees c geom hK hne a hdim i.property.1 (hx i) (hp i).2.1

end Langlands.Ngo.Nonstandard
