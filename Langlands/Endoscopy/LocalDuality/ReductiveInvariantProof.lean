import Langlands.Endoscopy.LocalDuality.ReductiveInvariant
import Langlands.GroupScheme.AlgebraicFundamentalGroupFunctorProof

/-! # Descent of the local invariant along z-extensions: the proof -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

section Functoriality

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

/-- Change of group on locally constant first cohomology respects composition. -/
theorem schemeH1Map_comp {G H J : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (g : H ⟶ J) (x : SchemeH1 F K G) :
    schemeH1Map F K g (schemeH1Map F K f x) = schemeH1Map F K (f ≫ g) x := by
  obtain ⟨c, z, hz, rfl⟩ := x
  apply Subtype.ext
  change Quotient.mk _ _ = Quotient.mk _ _
  congr 1

/-- Change of group along the identity is the identity. -/
theorem schemeH1Map_id {G : GroupScheme (Spec (CommRingCat.of F))} (x : SchemeH1 F K G) :
    schemeH1Map F K (𝟙 G) x = x := by
  obtain ⟨c, z, hz, rfl⟩ := x
  apply Subtype.ext
  change Quotient.mk _ _ = Quotient.mk _ _
  congr 1

variable [IsSepClosure F K]

/-- The map on torsion coinvariants of algebraic fundamental groups respects
composition. -/
theorem reductiveClassesMap_map {G H J : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H) (hJ : IsConnectedReductive J)
    (f : G ⟶ H) (g : H ⟶ J) (a : ReductiveClasses F K G hG) :
    reductiveClassesMap F K hH hJ g (reductiveClassesMap F K hG hH f a) =
      reductiveClassesMap F K hG hJ (f ≫ g) a := by
  have h := (GroupScheme.AlgebraicFundamentalGroup.algebraicFundamentalGroupFunctor F K).2
    G H J hG hH hJ (GroupScheme.AlgebraicFundamentalGroup.chosenChoice F G hG)
    (GroupScheme.AlgebraicFundamentalGroup.chosenChoice F H hH)
    (GroupScheme.AlgebraicFundamentalGroup.chosenChoice F J hJ) f g
  obtain ⟨c, hc⟩ := a
  apply Subtype.ext
  induction c using Representation.Coinvariants.induction_on with
  | h v => exact congrArg (Representation.Coinvariants.mk _) (LinearMap.congr_fun h v)

end Functoriality

section Descent

variable {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- Torus tests compose: a cocenter invariant upstairs pushes forward to a
cocenter invariant of the pushed-forward class. -/
theorem HasCocenterInvariant.map {W H : GroupScheme (Spec (CommRingCat.of F))}
    {hW : IsConnectedReductive W} (hH : IsConnectedReductive H) (r : W ⟶ H)
    {c : SchemeH1 F K W} {e : ReductiveClasses F K W hW}
    (he : HasCocenterInvariant F K W hW c e) :
    HasCocenterInvariant F K H hH (schemeH1Map F K r c) (reductiveClassesMap F K hW hH r e) := by
  intro T hT q d hd
  rw [reductiveClassesMap_map, schemeH1Map_comp]
  exact he T hT (r ≫ q) d hd

/-- Two compatible lifts along a homomorphism have cocenter invariants that are
images of one invariant on a common refinement. -/
theorem exists_refinement_invariant
    (hInv : ∀ (H : GroupScheme (Spec (CommRingCat.of F))) (hH : IsConnectedReductive H),
      HasSimplyConnectedDerivedGroup H →
      (∀ x : SchemeH1 F K H, ∃! a, HasCocenterInvariant F K H hH x a) ∧
      ∀ (x y : SchemeH1 F K H) (a : ReductiveClasses F K H hH),
        HasCocenterInvariant F K H hH x a → HasCocenterInvariant F K H hH y a → x = y)
    (hRef : ZExtensionRefinementStatement.{u})
    {G H : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    (hH : IsConnectedReductive H) (f : G ⟶ H)
    (z : ZExtension G) (y : SchemeH1 F K z.H)
    (b : ReductiveClasses F K z.H z.isZExtension.source_reductive)
    (hb : HasCocenterInvariant F K z.H z.isZExtension.source_reductive y b)
    (t : ZExtension H) (y' : SchemeH1 F K t.H)
    (b' : ReductiveClasses F K t.H t.isZExtension.source_reductive)
    (hb' : HasCocenterInvariant F K t.H t.isZExtension.source_reductive y' b')
    (hyy : schemeH1Map F K f (schemeH1Map F K z.p y) = schemeH1Map F K t.p y') :
    ∃ (w : ZExtension G) (e : ReductiveClasses F K w.H w.isZExtension.source_reductive),
      reductiveClassesMap F K z.isZExtension.source_reductive hG z.p b =
          reductiveClassesMap F K w.isZExtension.source_reductive hG w.p e ∧
        reductiveClassesMap F K t.isZExtension.source_reductive hH t.p b' =
          reductiveClassesMap F K w.isZExtension.source_reductive hH (w.p ≫ f) e := by
  obtain ⟨w, r, s, hr, hs, c, hc, hc'⟩ := hRef F K G H f z t y y' hyy
  obtain ⟨e, he, -⟩ := (hInv w.H w.isZExtension.source_reductive
    w.isZExtension.derived_simplyConnected).1 c
  have hre : b = reductiveClassesMap F K _ z.isZExtension.source_reductive r e := by
    refine ((hInv z.H z.isZExtension.source_reductive
      z.isZExtension.derived_simplyConnected).1 y).unique hb ?_
    rw [← hc]
    exact he.map z.isZExtension.source_reductive r
  have hse : b' = reductiveClassesMap F K _ t.isZExtension.source_reductive s e := by
    refine ((hInv t.H t.isZExtension.source_reductive
      t.isZExtension.derived_simplyConnected).1 y').unique hb' ?_
    rw [← hc']
    exact he.map t.isZExtension.source_reductive s
  refine ⟨w, e, ?_, ?_⟩
  · rw [hre, reductiveClassesMap_map, hr]
  · rw [hse, reductiveClassesMap_map, hs]

end Descent

/-- **Descent of the local invariant along z-extensions** (after Kottwitz,
*Stable trace formula: elliptic singular terms*, Theorem 1.2): the explicit
premises give a natural injection from locally constant first cohomology into
torsion coinvariants of the algebraic fundamental group, normalized on tori. -/
theorem reductiveInvariant : ReductiveInvariantStatement.{u} := by
  intro hTD hTF hCC hLC hCH hCI hReg hLift hRef hCls F K _ _ _ _ _ _ _
  have hInv := hCI hTD hTF hCC hLC hCH F K
  -- Every class has a lift with a cocenter invariant.
  have hex : ∀ (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
      (x : SchemeH1 F K G), ∃ a, HasReductiveInvariant F K G hG x a := by
    intro G hG x
    obtain ⟨z, ⟨y, hy⟩, -⟩ := hLift hReg F K G hG x x
    obtain ⟨b, hb, -⟩ := (hInv z.H z.isZExtension.source_reductive
      z.isZExtension.derived_simplyConnected).1 y
    exact ⟨_, z, y, b, hy, hb, rfl⟩
  -- Two lifts of the same class give the same image downstairs.
  have hsame : ∀ (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
      (z t : ZExtension G) (y : SchemeH1 F K z.H) (y' : SchemeH1 F K t.H)
      (b : ReductiveClasses F K z.H z.isZExtension.source_reductive)
      (b' : ReductiveClasses F K t.H t.isZExtension.source_reductive),
      HasCocenterInvariant F K z.H z.isZExtension.source_reductive y b →
      HasCocenterInvariant F K t.H t.isZExtension.source_reductive y' b' →
      schemeH1Map F K z.p y = schemeH1Map F K t.p y' →
      reductiveClassesMap F K z.isZExtension.source_reductive hG z.p b =
        reductiveClassesMap F K t.isZExtension.source_reductive hG t.p b' := by
    intro G hG z t y y' b b' hb hb' hyy
    obtain ⟨w, e, h₁, h₂⟩ := exists_refinement_invariant hInv hRef hG hG (𝟙 G) z y b hb t y' b'
      hb' (by rw [schemeH1Map_id]; exact hyy)
    rw [h₁, h₂, Category.comp_id]
  refine ⟨fun G hG => ⟨?_, ?_, ?_⟩, ?_⟩
  · -- Existence and uniqueness of the invariant.
    intro x
    obtain ⟨a, ha⟩ := hex G hG x
    refine ⟨a, ha, ?_⟩
    rintro a' ⟨t, y', b', hy', hb', rfl⟩
    obtain ⟨z, y, b, hy, hb, rfl⟩ := ha
    exact hsame G hG t z y' y b' b hb' hb (hy'.trans hy.symm)
  · -- Injectivity.
    rintro x x' a ⟨z, y, b, hy, hb, rfl⟩ ⟨z', y', b', hy', hb', hab⟩
    obtain ⟨t, ⟨u, hu⟩, ⟨u', hu'⟩⟩ := hLift hReg F K G hG x x'
    have hInvT := hInv t.H t.isZExtension.source_reductive t.isZExtension.derived_simplyConnected
    obtain ⟨c, hc, -⟩ := hInvT.1 u
    obtain ⟨c', hc', -⟩ := hInvT.1 u'
    have h₁ := hsame G hG t z u y c b hc hb (hu.trans hy.symm)
    have h₂ := hsame G hG t z' u' y' c' b' hc' hb' (hu'.trans hy'.symm)
    have hcc : c = c' := hCls hTF F K G t (h₁.trans (hab.symm.trans h₂.symm))
    subst hcc
    rw [← hu, ← hu', hInvT.2 u u' c hc hc']
  · -- Naturality.
    rintro H hH f x a ⟨z, y, b, hy, hb, rfl⟩
    obtain ⟨t, ⟨y', hy'⟩, -⟩ := hLift hReg F K H hH (schemeH1Map F K f x)
      (schemeH1Map F K f x)
    obtain ⟨b', hb', -⟩ := (hInv t.H t.isZExtension.source_reductive
      t.isZExtension.derived_simplyConnected).1 y'
    refine ⟨t, y', b', hy', hb', ?_⟩
    obtain ⟨w, e, h₁, h₂⟩ := exists_refinement_invariant hInv hRef hG hH f z y b hb t y' b'
      hb' (by rw [hy, hy'])
    rw [h₂, h₁, reductiveClassesMap_map]
  · -- Normalization on tori: test against the z-extension projection itself.
    intro T hT d hd x
    obtain ⟨z, ⟨y, hy⟩, -⟩ := hLift hReg F K T.toGrp hT.isConnectedReductive_of_fieldSplitting
      x x
    obtain ⟨b, hb, -⟩ := (hInv z.H z.isZExtension.source_reductive
      z.isZExtension.derived_simplyConnected).1 y
    refine ⟨z, y, b, hy, hb, ?_⟩
    have h := hb T hT z.p d hd
    rw [hy] at h
    exact h

end Langlands.Endoscopy.LocalDuality
