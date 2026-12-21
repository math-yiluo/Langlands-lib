import Langlands.Ngo.Hitchin.NormFrame

/-! # Agreement of the regular norm on arbitrary overlaps -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
universe u v w d e f

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section Cover
open MarkedModification

variable {G : Type v} [Group G] {Y Z : Scheme.{u}} {p : Z ⟶ Y}
  (σ : G →* Aut (Over.mk p)) (O : Y.Opens)

/-- Transitivity on geometric fibers above an open of the base. -/
def DeckTransitive : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b c : Spec (.of Ω) ⟶ Z),
    b ≫ p = c ≫ p → Set.range (b ≫ p) ⊆ (O : Set Y) → ∃ g : G, c = b ≫ (σ g).asIso.hom.left

variable {σ O} {V : Over Y} (hr : Set.range V.hom ⊆ (O : Set Y)) (l l' : V ⟶ Over.mk p)

include hr in
theorem DeckTransitive.hom_ext [Etale (p ∣_ O)] (ht : DeckTransitive σ O)
    {T : Over Y} {x y : V ⟶ T}
    (h : ∀ {U : Over Y} (a : U ⟶ V) (g : G), a ≫ l' = a ≫ l ≫ (σ g).asIso.hom →
      a ≫ x = a ≫ y) : x = y := by
  have : Etale (pullback.fst V.hom p) :=
    PointedSmoothLocus.etale_of_range (IsPullback.of_hasPullback _ _).flip O hr
  let m := sheet (p := p) (A := V) (l := l'.left) (Over.w l')
  let L (g : G) := l ≫ (σ g).asIso.hom
  let n (g : G) := sheet (p := p) (A := V) (l := (L g).left) (Over.w (L g))
  have inst (g : G) : IsOpenImmersion (n g) := sheet_open _
  let D (g : G) := m ⁻¹ᵁ (n g).opensRange
  have hc : TopologicalSpace.IsOpenCover D := by
    apply eq_top_iff.mpr
    intro z _
    let K := AlgebraicClosure (V.left.residueField z)
    let c := Spec.map (CommRingCat.ofHom (algebraMap (V.left.residueField z) K)) ≫
      V.left.fromSpecResidueField z
    have he (t : V ⟶ Over.mk p) : (c ≫ t.left) ≫ p = c ≫ V.hom :=
      (Category.assoc _ _ _).trans (congrArg (c ≫ ·) (Over.w t))
    obtain ⟨g, hg⟩ := ht K (c ≫ l.left) (c ≫ l'.left) ((he l).trans (he l').symm)
      (by rw [he]; rintro _ ⟨w, rfl⟩; exact hr ⟨c w, rfl⟩)
    have hs : c ≫ m = c ≫ n g := by
      apply pullback.hom_ext
      · simp only [m, n, Category.assoc, sheet_fst]
      · simp only [m, n, Category.assoc, sheet_snd, L, Over.comp_left]
        exact hg.trans (Category.assoc _ _ _)
    apply TopologicalSpace.Opens.mem_iSup.mpr
    refine ⟨g, ?_⟩
    change m z ∈ Set.range (n g)
    refine ⟨z, ?_⟩
    have e : c (IsLocalRing.closedPoint K) = z := V.left.fromSpecResidueField_apply z _
    rw [← e, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hs]
  apply Over.OverMorphism.ext
  apply Scheme.Cover.hom_ext (V.left.openCoverOfIsOpenCover D hc)
  intro g
  let a : Over.mk ((D g).ι ≫ V.hom) ⟶ V := Over.homMk (D g).ι rfl
  have hrange : Set.range (a.left ≫ m) ⊆ Set.range (n g) := by
    rintro _ ⟨z, rfl⟩
    exact z.property
  let f := IsOpenImmersion.lift (n g) (a.left ≫ m) hrange
  have hf : f ≫ n g = a.left ≫ m := IsOpenImmersion.lift_fac _ _ _
  have ha := congrArg (· ≫ pullback.fst V.hom p) hf
  simp only [n, m, Category.assoc, sheet_fst, Category.comp_id] at ha
  have hl := congrArg (· ≫ pullback.snd V.hom p) hf
  simp only [n, m, Category.assoc, sheet_snd, ha] at hl
  exact congrArg Over.Hom.left (h a g (Over.OverMorphism.ext hl.symm))

end Cover

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {a : Parameter X C A} {H : GroupScheme X.left}
  {Z : Scheme.{u}} (ν : Z ⟶ (splitCameralCover X P π a).left)
  {V U : Over (family X A).left} (hr : Set.range V.hom ⊆ (regularOpen X rs a : Set _))
  (l : V ⟶ Over.mk (ν ≫ (splitCameralCover X P π a).hom))

variable {D : Type w} [Group D] {L : Type d} {M : Type u} [AddCommGroup M]
  {N : Type e} [AddCommGroup N] {R : RootDatum L M N} (δ : D →* R.Aut)

namespace UnitRestriction
open RegularTorusFrame

variable {G : Type v} [Group G] [Fintype G] {I : Type f} [Fintype I]
  {J K : CommGroupScheme (family X A).left} {J₀ : CommGroupScheme C.left}
  (F : DeckSections P H (weylAction δ)) (α : SchemeAction H T) (hπ : α.IsInvariant π)
  (iG : G →* SemidirectProduct R.weylGroup D (weylAction δ))
  (σ : G →* Aut (Over.mk (ν ≫ (splitCameralCover X P π a).hom)))
  (hσ : ∀ g, (σ g).asIso.hom.left ≫ ν =
    ν ≫ (splitCameralAction X a π F α hπ (iG g)).asIso.hom.left)
  (E : UnitRestriction (ν ≫ (splitCameralCover X P π a).hom) J)
  (U₀ : PowerCoordinates J K I) (b : Module.Basis I ℤ N)
  (T₀ : RegularTorusChart rs π P J₀ M) (hT : T₀.RespectsDeck δ F α hπ)

include hσ hT in
/-- On a regular test, arbitrary lifts yield the same centralizer section. -/
theorem normAt_eq [Etale ((ν ≫ (splitCameralCover X P π a).hom) ∣_ regularOpen X rs a)]
    (ht : DeckTransitive σ (regularOpen X rs a))
    (l' : V ⟶ Over.mk (ν ≫ (splitCameralCover X P π a).hom)) (y : V ⟶ K.X) :
    E.normAt σ U₀ b R ((cameralRepresentation δ).comp iG) T₀ (ofLift ν hr l') l' y =
      E.normAt σ U₀ b R ((cameralRepresentation δ).comp iG) T₀ (ofLift ν hr l) l y := by
  apply DeckTransitive.hom_ext hr l l' ht
  intro W t g he
  have hw : Set.range W.hom ⊆ (regularOpen X rs a : Set _) := by
    rw [← Over.w t]
    rintro _ ⟨z, rfl⟩
    exact hr ⟨t.left z, rfl⟩
  rw [← normAt_natural, ← normAt_natural, ← ofLift_restrict ν hr l' t hw,
    ← ofLift_restrict ν hr l t hw, he, ← Category.assoc t l]
  exact E.normAt_move ν hw (t ≫ l) δ F α hπ iG σ hσ U₀ b T₀ hT g (t ≫ y)

end UnitRestriction
end Langlands.Ngo.Hitchin
