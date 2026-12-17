import Langlands.AlgebraicGeometry.IndSchemePresentation.ClosedSubfunctorProof
import Langlands.AlgebraicGeometry.IndSchemePresentation.ImmersionSubfunctorStatement
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.LocallyClosed

/-! # Presentations of locally closed subfunctors: proof -/

universe u v w

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.IndSchemePresentation

namespace ImmersionSubfunctor

open ClosedSubfunctor

section Algebra

/-- A set generates the unit ideal exactly when no prime ideal contains it. -/
theorem span_eq_top_iff {B : Type w} [CommRing B] (t : Set B) :
    Ideal.span t = ⊤ ↔ ∀ Q : PrimeSpectrum B, ∃ b ∈ t, b ∉ Q.asIdeal := by
  constructor
  · intro ht Q
    by_contra hQ
    simp only [not_exists, not_and, not_not] at hQ
    apply Q.2.ne_top
    rw [eq_top_iff, ← ht]
    exact Ideal.span_le.mpr hQ
  · intro h
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨b, hb, hbM⟩ := h ⟨M, hM.isPrime⟩
    exact hbM (hle (Ideal.subset_span hb))

/-- If the locally closed set `V(I) ∩ ⋃_{a ∈ s} D(a)` of `Spec C` is closed, then the condition
"`f` kills `I` and the image of `s` generates the unit ideal" on ring maps `f` out of `C` is
the vanishing of a single ideal. The set is open and closed in `V(I)`, so it is cut out in
`V(I)` by an idempotent of `C / I`. -/
theorem exists_ideal_of_isClosed {C : Type u} [CommRing C] (I : Ideal C) (s : Set C)
    (hT : IsClosed {p : PrimeSpectrum C | I ≤ p.asIdeal ∧ ∃ a ∈ s, a ∉ p.asIdeal}) :
    ∃ J : Ideal C, ∀ {B : Type u} [CommRing B] (f : C →+* B),
      (I ≤ RingHom.ker f ∧ Ideal.span (f '' s) = ⊤) ↔ J ≤ RingHom.ker f := by
  classical
  let π : C →+* C ⧸ I := Ideal.Quotient.mk I
  let D : Set (PrimeSpectrum (C ⧸ I)) := {P | ∃ a ∈ s, π a ∉ P.asIdeal}
  have hD : IsClopen D := by
    constructor
    · have e : D = PrimeSpectrum.comap π ⁻¹'
          {p : PrimeSpectrum C | I ≤ p.asIdeal ∧ ∃ a ∈ s, a ∉ p.asIdeal} := by
        ext P
        constructor
        · rintro ⟨a, ha, haP⟩
          refine ⟨fun x hx => ?_, a, ha, haP⟩
          show π x ∈ P.asIdeal
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
          exact P.asIdeal.zero_mem
        · rintro ⟨-, h⟩
          exact h
      rw [e]
      exact hT.preimage (PrimeSpectrum.continuous_comap π)
    · have e : D = ⋃ a ∈ s, (PrimeSpectrum.basicOpen (π a) : Set (PrimeSpectrum (C ⧸ I))) := by
        ext P
        simp [D]
      rw [e]
      exact isOpen_biUnion fun a _ => (PrimeSpectrum.basicOpen (π a)).2
  obtain ⟨e, he, hDe⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hD
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (I := I) (1 - e)
  refine ⟨I ⊔ Ideal.span {c}, fun {B} _ f => ?_⟩
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  refine and_congr_right fun hI => ?_
  let g : C ⧸ I →+* B := Ideal.Quotient.lift I f (fun a ha => hI ha)
  have hg : ∀ a, g (π a) = f a := fun a => rfl
  have key : ∀ Q : PrimeSpectrum B, (∃ a ∈ s, f a ∉ Q.asIdeal) ↔ g e ∉ Q.asIdeal := by
    intro Q
    have h1 : (∃ a ∈ s, f a ∉ Q.asIdeal) ↔ PrimeSpectrum.comap g Q ∈ D := Iff.rfl
    rw [h1, hDe]
    exact Iff.rfl
  have hge : g e * g e = g e := by rw [← map_mul, he.eq]
  rw [span_eq_top_iff, ← hg c, hc, map_sub, map_one, sub_eq_zero]
  simp only [Set.mem_image, exists_exists_and_eq_and]
  rw [forall_congr' key]
  constructor
  · intro hQ
    have hu : IsUnit (g e) := by
      by_contra hnu
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {g e})
        (by rwa [Ne, Ideal.span_singleton_eq_top])
      exact hQ ⟨M, hM.isPrime⟩ (hle (Ideal.mem_span_singleton_self _))
    exact (hu.mul_left_cancel (hge.trans (mul_one _).symm)).symm
  · intro h1 Q hQ
    rw [← h1] at hQ
    exact Q.2.ne_top ((Ideal.eq_top_iff_one _).mpr hQ)

end Algebra

section Field

variable {k : CommRingCat.{u}} {F F' : CommAlgCat.{u} k ⥤ Type v} {α : F' ⟶ F}

/-- For an immersion on affine tests, whether a point over a field comes from `F'` does not
change under extension of the field. -/
theorem map_mem_range_iff_of_isField (h : IsImmersionOnAffines α) {K L : CommAlgCat.{u} k}
    (hK : IsField K) (hL : Nontrivial L) (φ : K ⟶ L) (x : F.obj K) :
    F.map φ x ∈ Set.range (α.app L) ↔ x ∈ Set.range (α.app K) := by
  let _ := hK.toField
  obtain ⟨I, s, hIs⟩ := h.2 K x
  have key := hIs K (𝟙 K)
  rw [Functor.map_id_apply] at key
  rw [hIs L φ, key]
  have hker : RingHom.ker φ.hom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp φ.hom.toRingHom.injective
  have hker1 : RingHom.ker (𝟙 K : K ⟶ K).hom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp fun a b hab => hab
  rw [hker, hker1]
  refine and_congr_right fun _ => ?_
  have himg : (𝟙 K : K ⟶ K).hom '' s = s := by simp
  rw [himg, ← Ideal.map_span]
  rcases Ideal.eq_bot_or_top (Ideal.span s) with h0 | h0
  · rw [h0, Ideal.map_bot]
    exact ⟨fun h1 => absurd h1 bot_ne_top, fun h1 => absurd h1 bot_ne_top⟩
  · rw [h0, Ideal.map_top]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

end Field

section Points

variable {k : CommRingCat.{u}}

/-- A ring `R` with a morphism `Spec R → X` to a scheme `X` over `k` is a `k`-algebra through
the structure morphism of `X`. -/
noncomputable def algOf {X : Over (Spec k)} {R : CommRingCat.{u}} (g : Spec R ⟶ X.left) :
    CommAlgCat.{u} k :=
  letI : Algebra k R := (Spec.preimage (g ≫ X.hom)).hom.toAlgebra
  CommAlgCat.of k R

/-- A morphism `Spec R → X` as a point of `X` over `k`. -/
noncomputable def pointOf {X : Over (Spec k)} {R : CommRingCat.{u}} (g : Spec R ⟶ X.left) :
    (algSpec k).obj (op (algOf g)) ⟶ X :=
  Over.homMk g (Spec.map_preimage (g ≫ X.hom)).symm

/-- A ring map compatible with two points of `X` over `k` is compatible with the structure
maps from `k`. -/
theorem algebraMap_comp_of_factor {X : Over (Spec k)} {C D : CommAlgCat.{u} k}
    (t : (algSpec k).obj (op D) ⟶ X) (y : (algSpec k).obj (op C) ⟶ X)
    (φ : CommRingCat.of D ⟶ CommRingCat.of C) (e : Spec.map φ ≫ t.left = y.left) :
    CommRingCat.ofHom (algebraMap k D) ≫ φ = CommRingCat.ofHom (algebraMap k C) := by
  apply Spec.map_injective
  have h1 : t.left ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k D)) := Over.w t
  have h2 : y.left ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k C)) := Over.w y
  rw [Spec.map_comp, ← h1, ← h2, ← e]
  exact (Category.assoc _ _ _).symm

/-- A ring map `φ : D → C` with `Spec φ ≫ t = y` for points `t`, `y` of `X` over `k`, as a map
of `k`-algebras. -/
noncomputable def homOfFactor {X : Over (Spec k)} {C D : CommAlgCat.{u} k}
    (t : (algSpec k).obj (op D) ⟶ X) (y : (algSpec k).obj (op C) ⟶ X)
    (φ : CommRingCat.of D ⟶ CommRingCat.of C) (e : Spec.map φ ≫ t.left = y.left) : D ⟶ C :=
  CommAlgCat.ofHom
    { toRingHom := φ.hom
      commutes' := fun r =>
        congrArg (fun g : CommRingCat.of k ⟶ CommRingCat.of C => g.hom r)
          (algebraMap_comp_of_factor t y φ e) }

theorem homOfFactor_spec {X : Over (Spec k)} {C D : CommAlgCat.{u} k}
    (t : (algSpec k).obj (op D) ⟶ X) (y : (algSpec k).obj (op C) ⟶ X)
    (φ : CommRingCat.of D ⟶ CommRingCat.of C) (e : Spec.map φ ≫ t.left = y.left) :
    (algSpec k).map (homOfFactor t y φ e).op ≫ t = y := by
  ext1
  exact e

/-- The residue field of `X` at `z`, a `k`-algebra through the structure morphism of `X`. -/
noncomputable abbrev residueAlg (X : Over (Spec k)) (z : X.left) : CommAlgCat.{u} k :=
  algOf (X := X) (X.left.fromSpecResidueField z)

/-- The canonical point `Spec κ(z) → X` of `X` over `k`. -/
noncomputable abbrev residuePoint (X : Over (Spec k)) (z : X.left) :
    (algSpec k).obj (op (residueAlg X z)) ⟶ X :=
  pointOf (X.left.fromSpecResidueField z)

theorem isField_residueAlg (X : Over (Spec k)) (z : X.left) : IsField (residueAlg X z) :=
  Field.toIsField (X.left.residueField z)

instance (X : Over (Spec k)) (z : X.left) : Nontrivial (residueAlg X z) :=
  inferInstanceAs (Nontrivial (X.left.residueField z))

/-- The residue field of a `k`-algebra `C` at a prime `p`, a `k`-algebra through `C`. -/
noncomputable abbrev residueFieldAlg (C : CommAlgCat.{u} k) (p : PrimeSpectrum C) :
    CommAlgCat.{u} k :=
  letI : Algebra k p.asIdeal.ResidueField :=
    ((algebraMap C p.asIdeal.ResidueField).comp (algebraMap k C)).toAlgebra
  CommAlgCat.of k p.asIdeal.ResidueField

instance (C : CommAlgCat.{u} k) (p : PrimeSpectrum C) : Nontrivial (residueFieldAlg C p) :=
  inferInstanceAs (Nontrivial p.asIdeal.ResidueField)

theorem isField_residueFieldAlg (C : CommAlgCat.{u} k) (p : PrimeSpectrum C) :
    IsField (residueFieldAlg C p) :=
  Field.toIsField p.asIdeal.ResidueField

/-- The residue map of a `k`-algebra `C` at a prime `p`, as a map of `k`-algebras. -/
noncomputable def residueHom (C : CommAlgCat.{u} k) (p : PrimeSpectrum C) :
    C ⟶ residueFieldAlg C p :=
  letI : Algebra k p.asIdeal.ResidueField :=
    ((algebraMap C p.asIdeal.ResidueField).comp (algebraMap k C)).toAlgebra
  CommAlgCat.ofHom
    { toRingHom := algebraMap C p.asIdeal.ResidueField
      commutes' := fun _ => rfl }

theorem ker_residueHom (C : CommAlgCat.{u} k) (p : PrimeSpectrum C) :
    RingHom.ker (residueHom C p).hom = p.asIdeal :=
  Ideal.ker_algebraMap_residueField p.asIdeal

theorem residueHom_eq_zero_iff (C : CommAlgCat.{u} k) (p : PrimeSpectrum C) (a : C) :
    (residueHom C p).hom a = 0 ↔ a ∈ p.asIdeal := by
  rw [← RingHom.mem_ker, ker_residueHom]

set_option backward.isDefEq.respectTransparency.types false in
/-- A morphism `g : Spec R → X` composed with the inclusion of the residue field of `R` at `p`
factors through the residue field of `X` at `g p`. -/
theorem specMap_residueField_comp {R : CommRingCat.{u}} {X : Scheme.{u}} (g : Spec R ⟶ X)
    (p : Spec R) :
    Spec.map (g.residueFieldMap p ≫ (Scheme.Spec.residueFieldIso R p).hom) ≫
        X.fromSpecResidueField (g p) =
      Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)) ≫ g := by
  rw [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

end Points

section Locus

variable {k : CommRingCat.{u}} {F F' : CommAlgCat.{u} k ⥤ Type v} {α : F' ⟶ F}

/-- The points `z` of `Y` whose residue field point `Spec κ(z) → Y` is sent into `F'`. -/
def locus (S : SchemePoints F) (α : F' ⟶ F) : Set S.Y.left :=
  {z | S.pts _ (residuePoint S.Y z) ∈ Set.range (α.app _)}

variable (h : IsImmersionOnAffines α) (S : SchemePoints F)
include h

/-- A point of `Y` over a nonzero `k`-algebra that factors through the residue field at `z`
comes from `F'` exactly when `z` lies in the locus. -/
theorem mem_locus_iff_of_eq (z : S.Y.left) {C : CommAlgCat.{u} k} [Nontrivial C]
    (y : (algSpec k).obj (op C) ⟶ S.Y) (ψ : S.Y.left.residueField z ⟶ CommRingCat.of C)
    (e : Spec.map ψ ≫ S.Y.left.fromSpecResidueField z = y.left) :
    z ∈ locus S α ↔ S.pts C y ∈ Set.range (α.app C) := by
  have hn : F.map (homOfFactor (residuePoint S.Y z) y ψ e) (S.pts _ (residuePoint S.Y z)) =
      S.pts C y :=
    (S.natural _ _).trans (congrArg (S.pts C) (homOfFactor_spec (residuePoint S.Y z) y ψ e))
  rw [← hn]
  exact (map_mem_range_iff_of_isField h (isField_residueAlg S.Y z) inferInstance _ _).symm

/-- The image of a point `z` of `Y'` under `f : Y' → Y` lies in the locus exactly when the
residue field point of `Y'` at `z`, followed by `f`, is sent into `F'`. -/
theorem map_mem_locus_iff {Y' : Over (Spec k)} (f : Y' ⟶ S.Y) (z : Y'.left) :
    f.left z ∈ locus S α ↔ S.pts _ (residuePoint Y' z ≫ f) ∈ Set.range (α.app _) :=
  mem_locus_iff_of_eq h S (f.left z) (residuePoint Y' z ≫ f) (f.left.residueFieldMap z)
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f.left z)

/-- A point `t` of `Y` over `C` sends the prime `p` into the locus exactly when the image of
`t` in `F` at the residue field of `p` comes from `F'`. -/
theorem mem_locus_iff_map {C : CommAlgCat.{u} k} (t : (algSpec k).obj (op C) ⟶ S.Y)
    (p : PrimeSpectrum C) :
    t.left p ∈ locus S α ↔ F.map (residueHom C p) (S.pts C t) ∈ Set.range (α.app _) := by
  rw [S.natural]
  exact mem_locus_iff_of_eq h S (t.left p) _
    (t.left.residueFieldMap p ≫ (Scheme.Spec.residueFieldIso (CommRingCat.of C) p).hom)
    (specMap_residueField_comp (R := CommRingCat.of C) t.left p)

/-- In terms of the locally closed condition `(I, s)` describing the pullback of `F'` along a
point `t` of `Y`, the primes sent into the locus are those of `V(I) ∩ ⋃_{a ∈ s} D(a)`. -/
theorem mem_locus_iff_of_spec {C : CommAlgCat.{u} k} (t : (algSpec k).obj (op C) ⟶ S.Y)
    {I : Ideal C} {s : Set C}
    (hIs : ∀ (B : CommAlgCat.{u} k) (f : C ⟶ B), F.map f (S.pts C t) ∈ Set.range (α.app B) ↔
      I ≤ RingHom.ker f.hom ∧ Ideal.span (f.hom '' s) = ⊤)
    (p : PrimeSpectrum C) :
    t.left p ∈ locus S α ↔ I ≤ p.asIdeal ∧ ∃ a ∈ s, a ∉ p.asIdeal := by
  rw [mem_locus_iff_map h S t p, hIs, ker_residueHom]
  refine and_congr_right fun _ => ⟨fun hs => ?_, fun ⟨a, ha, hap⟩ => ?_⟩
  · by_contra hne
    simp only [not_exists, not_and, not_not] at hne
    have h0 : Ideal.span ((residueHom C p).hom '' s) = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro _ ⟨a, ha, rfl⟩
      exact (residueHom_eq_zero_iff C p a).mpr (hne a ha)
    exact bot_ne_top (h0.symm.trans hs)
  · have hne : (residueHom C p).hom a ≠ 0 := fun h0 => hap ((residueHom_eq_zero_iff C p a).mp h0)
    obtain ⟨b, hb⟩ := (isField_residueFieldAlg C p).mul_inv_cancel hne
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨a, ha, rfl⟩) (IsUnit.of_mul_eq_one _ hb)

end Locus

section Open

variable {k : CommRingCat.{u}} {F F' : CommAlgCat.{u} k ⥤ Type v} {α : F' ⟶ F}

/-- A continuous map with image in the coborder of `Z` pulls `Z` back to a closed set. -/
theorem isClosed_preimage_of_mem_coborder {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) {Z : Set Y}
    (h : ∀ x, f x ∈ coborder Z) : IsClosed (f ⁻¹' Z) := by
  have e : f ⁻¹' Z = f ⁻¹' closure Z := by
    ext x
    refine ⟨fun hx => subset_closure hx, fun hx => ?_⟩
    have hx' := h x
    rw [coborder_eq_union_closure_compl] at hx'
    exact hx'.resolve_right fun h' => h' hx
  rw [e]
  exact isClosed_closure.preimage hf

variable (h : IsImmersionOnAffines α) (S : SchemePoints F)
include h

/-- The locus is locally closed: its coborder is open. On an affine chart of `Y` it is
`V(I) ∩ ⋃_{a ∈ s} D(a)` for the data `(I, s)` of the chart. -/
theorem isOpen_coborder_locus : IsOpen (coborder (locus S α)) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.Y.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have hg : Topology.IsOpenEmbedding hU.fromSpec := hU.fromSpec.isOpenEmbedding
  obtain ⟨q, hq⟩ : x ∈ Set.range hU.fromSpec := by rwa [IsAffineOpen.range_fromSpec]
  let t := chart S.Y ⟨U, hU⟩
  obtain ⟨I, s, hIs⟩ := h.2 _ (S.pts _ t)
  have hT : IsLocallyClosed (hU.fromSpec ⁻¹' locus S α) := by
    refine ⟨_, _, isOpen_biUnion (s := s) fun a _ => (PrimeSpectrum.basicOpen a).isOpen,
      PrimeSpectrum.isClosed_zeroLocus (I : Set _), ?_⟩
    ext p
    refine (mem_locus_iff_of_spec h S t hIs p).trans ?_
    refine ⟨fun ⟨h1, a, ha, hap⟩ => ⟨Set.mem_biUnion ha hap, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, ?_⟩⟩
    obtain ⟨a, ha, hap⟩ := Set.mem_iUnion₂.mp h1
    exact ⟨a, ha, hap⟩
  have hO : IsOpen (hU.fromSpec ⁻¹' coborder (locus S α)) := by
    rw [← hg.coborder_preimage]
    exact isLocallyClosed_iff_isOpen_coborder.mp hT
  refine ⟨hU.fromSpec '' (hU.fromSpec ⁻¹' coborder (locus S α)), Set.image_preimage_subset _ _,
    hg.isOpenMap _ hO, q, ?_, hq⟩
  change hU.fromSpec q ∈ coborder (locus S α)
  rw [hq]
  exact hx

/-- The open subset of `Y` in which the locus is closed. -/
def coborderOpens : S.Y.left.Opens :=
  ⟨coborder (locus S α), isOpen_coborder_locus h S⟩

/-- The open subscheme of `Y` in which the locus is closed, over `k`. -/
noncomputable abbrev openPart : Over (Spec k) :=
  Over.mk ((coborderOpens h S).ι ≫ S.Y.hom)

/-- The inclusion of the open subscheme into `Y`. -/
noncomputable def openPartι : openPart h S ⟶ S.Y :=
  Over.homMk (coborderOpens h S).ι rfl

/-- The open subscheme with the points of `F` given by those of `Y`. -/
noncomputable def restrict : SchemePoints F where
  Y := openPart h S
  pts A t := S.pts A (t ≫ openPartι h S)
  natural f _ := (S.natural f _).trans (congrArg (S.pts _) (Category.assoc _ _ _).symm)

/-- On the open subscheme the pullback of `F'` along every point is closed: the locally closed
subset `V(I) ∩ ⋃_{a ∈ s} D(a)` it defines is the preimage of the locus, which is closed in the
open subscheme. -/
theorem isClosed_restrict : (restrict h S).IsClosed α := by
  intro A t
  obtain ⟨I, s, hIs⟩ := h.2 A (S.pts A (t ≫ openPartι h S))
  have hT : IsClosed {p : PrimeSpectrum A | I ≤ p.asIdeal ∧ ∃ a ∈ s, a ∉ p.asIdeal} := by
    have e : {p : PrimeSpectrum A | I ≤ p.asIdeal ∧ ∃ a ∈ s, a ∉ p.asIdeal} =
        (t ≫ openPartι h S).left ⁻¹' locus S α := by
      ext p
      exact (mem_locus_iff_of_spec h S (t ≫ openPartι h S) hIs p).symm
    rw [e]
    exact isClosed_preimage_of_mem_coborder (t ≫ openPartι h S).left.continuous
      fun x => (t.left x).2
  obtain ⟨J, hJ⟩ := exists_ideal_of_isClosed I s hT
  exact ⟨J, fun B f => (hIs B f).trans (hJ f.hom.toRingHom)⟩

end Open

section Part

variable {k : CommRingCat.{u}} {F F' : CommAlgCat.{u} k ⥤ Type v} {α : F' ⟶ F}
variable (h : IsImmersionOnAffines α) (S : SchemePoints F)

/-- The locally closed subscheme of `Y` over which `F'` lives: the closed subscheme of the open
subscheme `W` cut out by the ideal sheaf of the pullback of `F'`. -/
noncomputable abbrev part : Over (Spec k) :=
  closedPart (restrict h S) (isClosed_restrict h S)

/-- The immersion of the locally closed subscheme into `Y`. -/
noncomputable def partι : part h S ⟶ S.Y :=
  closedPartι (restrict h S) (isClosed_restrict h S) ≫ openPartι h S

instance isImmersion_partι : IsImmersion (partι h S).left := by
  have : IsImmersion (closedPartι (restrict h S) (isClosed_restrict h S)).left := inferInstance
  have : IsImmersion (coborderOpens h S).ι := inferInstance
  exact @IsImmersion.comp _ _ _ (closedPartι (restrict h S) (isClosed_restrict h S)).left
    (coborderOpens h S).ι ‹_› ‹_›

/-- The point of `F'` attached to a point of the locally closed subscheme. -/
noncomputable abbrev partPoints (A : CommAlgCat.{u} k)
    (y : (algSpec k).obj (op A) ⟶ part h S) : F'.obj A :=
  closedPoints (restrict h S) (isClosed_restrict h S) A y

theorem app_partPoints (A : CommAlgCat.{u} k) (y : (algSpec k).obj (op A) ⟶ part h S) :
    α.app A (partPoints h S A y) = S.pts A (y ≫ partι h S) :=
  (app_closedPoints _ _ A y).trans (congrArg (S.pts A) (Category.assoc _ _ _))

theorem pts_partι_mem {C : CommAlgCat.{u} k} (y : (algSpec k).obj (op C) ⟶ part h S) :
    S.pts C (y ≫ partι h S) ∈ Set.range (α.app C) :=
  ⟨_, app_partPoints h S C y⟩

/-- A point of `Y` sent into `F'` stays so after composing with any morphism of affine
schemes over `k`. -/
theorem pts_comp_mem {C D : CommAlgCat.{u} k} (t : (algSpec k).obj (op D) ⟶ S.Y)
    (ht : S.pts D t ∈ Set.range (α.app D))
    (y : (algSpec k).obj (op C) ⟶ (algSpec k).obj (op D)) :
    S.pts C (y ≫ t) ∈ Set.range (α.app C) := by
  obtain ⟨x, hx⟩ := ht
  refine ⟨F'.map ((algSpec.fullyFaithful (R := k)).preimage y).unop x, ?_⟩
  rw [NatTrans.naturality_apply, hx, S.natural]
  exact congrArg (fun z => S.pts C (z ≫ t)) ((algSpec.fullyFaithful (R := k)).map_preimage y)

include h in
/-- A morphism to `Y` whose points are all sent into `F'` lands in the open subscheme. -/
theorem range_subset_coborder {Y' : Over (Spec k)} (t : Y' ⟶ S.Y)
    (ht : ∀ (C : CommAlgCat.{u} k) (y : (algSpec k).obj (op C) ⟶ Y'),
      S.pts C (y ≫ t) ∈ Set.range (α.app C)) :
    Set.range t.left ⊆ Set.range (coborderOpens h S).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨z, rfl⟩
  exact subset_coborder ((map_mem_locus_iff h S t z).mpr (ht _ _))

/-- The factorization through the open subscheme of a morphism whose points are all sent
into `F'`. -/
noncomputable def liftOpen {Y' : Over (Spec k)} (t : Y' ⟶ S.Y)
    (ht : ∀ (C : CommAlgCat.{u} k) (y : (algSpec k).obj (op C) ⟶ Y'),
      S.pts C (y ≫ t) ∈ Set.range (α.app C)) : Y' ⟶ openPart h S :=
  Over.homMk (IsOpenImmersion.lift (coborderOpens h S).ι t.left (range_subset_coborder h S t ht))
    (by
      change _ ≫ (coborderOpens h S).ι ≫ S.Y.hom = Y'.hom
      rw [← Category.assoc, IsOpenImmersion.lift_fac]
      exact Over.w t)

theorem liftOpen_openPartι {Y' : Over (Spec k)} (t : Y' ⟶ S.Y)
    (ht : ∀ (C : CommAlgCat.{u} k) (y : (algSpec k).obj (op C) ⟶ Y'),
      S.pts C (y ≫ t) ∈ Set.range (α.app C)) :
    liftOpen h S t ht ≫ openPartι h S = t := by
  ext1
  exact IsOpenImmersion.lift_fac _ _ _

/-- The factorization through the locally closed subscheme of a morphism whose points are all
sent into `F'`. -/
noncomputable def liftPart {Y' : Over (Spec k)} (t : Y' ⟶ S.Y)
    (ht : ∀ (C : CommAlgCat.{u} k) (y : (algSpec k).obj (op C) ⟶ Y'),
      S.pts C (y ≫ t) ∈ Set.range (α.app C)) : Y' ⟶ part h S :=
  liftClosedPart (restrict h S) (isClosed_restrict h S) (liftOpen h S t ht)
    (le_ker_of_points _ _ _ fun C y => by
      have e : (y ≫ liftOpen h S t ht) ≫ openPartι h S = y ≫ t :=
        (Category.assoc _ _ _).trans (congrArg (y ≫ ·) (liftOpen_openPartι h S t ht))
      exact (congrArg (· ∈ Set.range (α.app C)) (congrArg (S.pts C) e)).mpr (ht C y))

theorem liftPart_partι {Y' : Over (Spec k)} (t : Y' ⟶ S.Y)
    (ht : ∀ (C : CommAlgCat.{u} k) (y : (algSpec k).obj (op C) ⟶ Y'),
      S.pts C (y ≫ t) ∈ Set.range (α.app C)) :
    liftPart h S t ht ≫ partι h S = t :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ openPartι h S) (liftClosedPart_closedPartι _ _ _ _)).trans
      (liftOpen_openPartι h S t ht))

/-- The underlying set of the locally closed subscheme is the locus. -/
theorem range_partι : Set.range (partι h S).left = locus S α := by
  apply subset_antisymm
  · rintro _ ⟨z, rfl⟩
    exact (map_mem_locus_iff h S (partι h S) z).mpr (pts_partι_mem h S _)
  · intro z hz
    have hr : ∀ (C : CommAlgCat.{u} k)
        (y : (algSpec k).obj (op C) ⟶ (algSpec k).obj (op (residueAlg S.Y z))),
        S.pts C (y ≫ residuePoint S.Y z) ∈ Set.range (α.app C) :=
      fun C y => pts_comp_mem S (residuePoint S.Y z) hz y
    refine ⟨(liftPart h S (residuePoint S.Y z) hr).left
      (IsLocalRing.closedPoint (S.Y.left.residueField z)), ?_⟩
    have e := congrArg (fun f => f.left (IsLocalRing.closedPoint (S.Y.left.residueField z)))
      (liftPart_partι h S (residuePoint S.Y z) hr)
    exact e.trans (Scheme.fromSpecResidueField_apply z _)

theorem restrict_injective (hinj : ∀ A, Function.Injective (S.pts A)) (A : CommAlgCat.{u} k) :
    Function.Injective ((restrict h S).pts A) := by
  intro y y' e
  have e' := congrArg CommaMorphism.left (hinj A e)
  ext1
  exact (cancel_mono (coborderOpens h S).ι).mp e'

end Part

section Presentation

variable {k : CommRingCat.{u}} {F F' : CommAlgCat.{u} k ⥤ Type v} {α : F' ⟶ F}
variable (h : IsImmersionOnAffines α) (P : IndSchemePresentation F)

/-- The `n`-th stage of the presentation of `F'`: the locally closed subscheme of the `n`-th
stage of `P` over which `F'` lives. -/
noncomputable abbrev stage (n : ℕ) : Over (Spec k) :=
  part h (ofStage P n)

/-- The immersion of the `n`-th stage into the `n`-th stage of `P`. -/
noncomputable abbrev stageι (n : ℕ) : stage h P n ⟶ P.X n :=
  partι h (ofStage P n)

theorem step_mem (n : ℕ) (C : CommAlgCat.{u} k) (y : (algSpec k).obj (op C) ⟶ stage h P n) :
    P.points (n + 1) C (y ≫ stageι h P n ≫ P.step n) ∈ Set.range (α.app C) := by
  have e := P.compatible n C (y ≫ stageι h P n)
  rw [Category.assoc] at e
  exact (congrArg (· ∈ Set.range (α.app C)) e).mpr (pts_partι_mem h (ofStage P n) y)

/-- The transition maps, restricting those of `P`. -/
noncomputable def stageStep (n : ℕ) : stage h P n ⟶ stage h P (n + 1) :=
  liftPart h (ofStage P (n + 1)) (stageι h P n ≫ P.step n) (step_mem h P n)

theorem stageStep_stageι (n : ℕ) :
    stageStep h P n ≫ stageι h P (n + 1) = stageι h P n ≫ P.step n :=
  liftPart_partι _ _ _ _

include h in
/-- A point of the `n`-th stage of `P` lies in the locus exactly when its image in the next
stage does. -/
theorem mem_locus_step (n : ℕ) (x : (P.X n).left) :
    (P.step n).left x ∈ locus (ofStage P (n + 1)) α ↔ x ∈ locus (ofStage P n) α := by
  rw [map_mem_locus_iff h (ofStage P (n + 1)) (P.step n) x]
  exact Iff.of_eq (congrArg (· ∈ Set.range _) (P.compatible n _ _))

theorem isClosedImmersion_stageStep (n : ℕ) : IsClosedImmersion (stageStep h P n).left := by
  have e : (stageStep h P n).left ≫ (stageι h P (n + 1)).left =
      (stageι h P n).left ≫ (P.step n).left := by
    rw [← Over.comp_left, stageStep_stageι, Over.comp_left]
  have := P.closed n
  have : IsPreimmersion ((stageStep h P n).left ≫ (stageι h P (n + 1)).left) := by
    rw [e]
    infer_instance
  have : IsPreimmersion (stageStep h P n).left :=
    IsPreimmersion.of_comp _ (stageι h P (n + 1)).left
  apply IsClosedImmersion.of_isPreimmersion
  have hr : Set.range (stageStep h P n).left =
      (stageι h P (n + 1)).left ⁻¹' Set.range (P.step n).left := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(stageι h P n).left x, (congrArg (fun f => f x) e).symm⟩
    · rintro ⟨x, hx⟩
      have hx' : x ∈ locus (ofStage P n) α := by
        rw [← mem_locus_step h P n x, hx, ← range_partι h (ofStage P (n + 1))]
        exact ⟨y, rfl⟩
      rw [← range_partι h (ofStage P n)] at hx'
      obtain ⟨x', rfl⟩ := hx'
      refine ⟨x', (stageι h P (n + 1)).left.isEmbedding.injective ?_⟩
      exact (congrArg (fun f => f x') e).trans hx
  rw [hr]
  exact (P.step n).left.isClosedEmbedding.isClosed_range.preimage
    (stageι h P (n + 1)).left.continuous

theorem exhaustive_partPoints (A : CommAlgCat.{u} k) (x : F'.obj A) :
    ∃ n, x ∈ Set.range (partPoints h (ofStage P n) A) := by
  obtain ⟨n, t, ht⟩ := P.exhaustive A (α.app A x)
  have hmem : ∀ (C : CommAlgCat.{u} k) (y : (algSpec k).obj (op C) ⟶ (algSpec k).obj (op A)),
      (ofStage P n).pts C (y ≫ t) ∈ Set.range (α.app C) :=
    fun C y => pts_comp_mem (ofStage P n) t ⟨x, ht.symm⟩ y
  refine ⟨n, liftPart h (ofStage P n) t hmem, h.1 A ?_⟩
  exact (app_partPoints h (ofStage P n) A _).trans
    ((congrArg (P.points n A) (liftPart_partι h (ofStage P n) t hmem)).trans ht)

/-- The presentation of `F'` by the locally closed subschemes of the stages of `P`. -/
noncomputable def presentation : IndSchemePresentation F' where
  X := stage h P
  step := stageStep h P
  closed := isClosedImmersion_stageStep h P
  points n := partPoints h (ofStage P n)
  injective n := closedPoints_injective _ _ (restrict_injective h (ofStage P n) (P.injective n))
  natural n := closedPoints_natural _ _ h.1
  compatible n A x := by
    apply h.1 A
    rw [app_partPoints, app_partPoints]
    have e : (x ≫ stageStep h P n) ≫ stageι h P (n + 1) = (x ≫ stageι h P n) ≫ P.step n :=
      (Category.assoc _ _ _).trans
        ((congrArg (x ≫ ·) (stageStep_stageι h P n)).trans (Category.assoc _ _ _).symm)
    exact (congrArg (P.points (n + 1) A) e).trans (P.compatible n A _)
  exhaustive A x := exhaustive_partPoints h P A x

/-- Over a Noetherian base the stages are of finite type: locally of finite type as immersions
into stages of finite type, and quasi-compact as subspaces of Noetherian spaces. -/
theorem finiteType_stage [IsNoetherianRing k] (hP : P.FiniteType) (n : ℕ) :
    LocallyOfFiniteType (stage h P n).hom ∧ QuasiCompact (stage h P n).hom := by
  have := (hP n).1
  have := (hP n).2
  have : AlgebraicGeometry.IsNoetherian (P.X n).left := by
    have := LocallyOfFiniteType.isLocallyNoetherian (P.X n).hom
    have := QuasiCompact.compactSpace_of_compactSpace (P.X n).hom
    exact {}
  have : TopologicalSpace.NoetherianSpace (stage h P n).left := by
    rw [TopologicalSpace.noetherianSpace_iff_isCompact]
    intro s
    exact ((stageι h P n).left.isEmbedding.isCompact_iff).mpr
      (TopologicalSpace.NoetherianSpace.isCompact _)
  refine ⟨?_, inferInstance⟩
  have : IsImmersion (coborderOpens h (ofStage P n)).ι := inferInstance
  have : LocallyOfFiniteType ((coborderOpens h (ofStage P n)).ι ≫ (P.X n).hom) := inferInstance
  have : LocallyOfFiniteType (idealSheaf _ (isClosed_restrict h (ofStage P n))).subschemeι :=
    inferInstance
  exact @locallyOfFiniteType_comp _ _ _
    (idealSheaf _ (isClosed_restrict h (ofStage P n))).subschemeι
    ((coborderOpens h (ofStage P n)).ι ≫ (P.X n).hom) ‹_› ‹_›

end Presentation

end ImmersionSubfunctor

open ImmersionSubfunctor ClosedSubfunctor in
/-- A locally closed subfunctor of a functor with a sequential presentation by schemes of
finite type over a Noetherian ring is presented by the locally closed subschemes of the stages
that represent it. -/
theorem immersionSubfunctorStatement : ImmersionSubfunctorStatement.{u, v} := by
  intro k _ F F' α h P hP
  exact ⟨presentation h P, stageι h P, fun n => isImmersion_partι h (ofStage P n),
    fun n A y => app_partPoints h _ A y, finiteType_stage h P hP⟩

end Langlands.IndSchemePresentation
