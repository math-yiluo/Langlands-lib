import Langlands.Endoscopy.LocalDuality.ReductiveDuality
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.Rational.SplitTorusIsogenyCocharacterLinear

/-! # Local reductive duality from the natural invariant -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj

universe u

section Assembly

variable (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
  (G : GroupScheme (Spec (CommRingCat.of F)))

private theorem classMap_of_invariant (hG : IsQuasiSplit G)
    (hinv : ReductiveInvariant.{u}) (hsurj : ReductiveSurjectivity.{u}) :
    ∃! d, IsReductiveClassMap F K G hG.isConnectedReductive d := by
  obtain ⟨hex, hsep, _⟩ := (hinv F K).1 G hG.isConnectedReductive
  choose φ hφ using fun x => (hex x).exists
  have inj : Function.Injective φ := by
    intro x y hxy
    exact hsep x y _ (hφ x) (hxy.symm ▸ hφ y)
  have surj : Function.Surjective φ := by
    intro a
    obtain ⟨x, hx⟩ := hsurj F K G hG a
    exact ⟨x, (hex x).unique (hφ x) hx⟩
  refine ⟨Equiv.ofBijective φ ⟨inj, surj⟩, hφ, ?_⟩
  intro d hd
  exact Equiv.ext fun x => (hex x).unique (hd x) (hφ x)

private theorem neutral_iff_of_torus (hG : IsConnectedReductive G)
    (htor : TorusDualityStatement.{u}) (hinv : ReductiveInvariant.{u})
    (d : SchemeH1 F K G ≃ ReductiveClasses F K G hG) (hd : IsReductiveClassMap F K G hG d) :
    ∀ x : SchemeH1 F K G, x.val = neutral _ _ ↔ d x = 1 := by
  let a := chosenChoice F G hG
  have hT := a.isMaximal.1
  obtain ⟨δ, hδ⟩ := (htor F K a.torus hT).1.2.2.1.exists
  have hunit := (hinv F K).2 a.torus hT δ hδ 1
  rw [map_one, map_one] at hunit
  have hpush := ((hinv F K).1 a.torus.toGrp hT.isConnectedReductive_of_fieldSplitting).2.2
    G hG a.inclusion _ _ hunit
  rw [map_one] at hpush
  -- The torus unit represents the constant cocycle, also after inclusion in G.
  let z := schemeH1Map F K a.inclusion (1 : TorusH1 F K a.torus)
  have hz : d z = 1 := (((hinv F K).1 G hG).1 z).unique (hd z) hpush
  have hval : z.val = neutral _ _ :=
    congrArg (Quotient.mk _) (Subtype.ext (funext fun _ =>
      map_one (affinePointsTarget a.torus.toGrp a.inclusion (CommAlgCat.of F K))))
  intro x
  rw [← hz, d.injective.eq_iff, ← hval, Subtype.val_inj]

private theorem dualityAt_of_invariant (hG : IsQuasiSplit G)
    (hcomp : ComponentDualityStatement.{u,u}) (htor : TorusDualityStatement.{u})
    (hinv : ReductiveInvariant.{u}) (hsurj : ReductiveSurjectivity.{u}) :
    ReductiveDualityAt F K G hG.isConnectedReductive := by
  have hred := hG.isConnectedReductive
  have : Module.Finite ℤ (fundamentalGroup F G K hred) := by
    let a := chosenChoice F G hred
    have hs := isSplitTorus_baseChange_of_isSepClosure (E := K) a.torus a.isMaximal.1
    have : Module.Finite ℤ (a.lattice K) := hs.finite_cocharacterLattice
    exact Module.Finite.of_surjective (a.projection K) (a.corootImage K).mkQ_surjective
  let ρ := fundamentalGroupGalois F G K hred
  obtain ⟨htors, hπ, r, hr⟩ := hcomp ρ
  have hclass := classMap_of_invariant F K G hG hinv hsurj
  obtain ⟨d₀, _⟩ := hclass.exists
  refine ⟨Finite.of_injective d₀ d₀.injective, hπ, hclass, ?_⟩
  intro d hd
  let := d.commGroup
  -- Pull back the character of the torsion coinvariants along the class map.
  let e : Components ρ ≃* ReductiveCharacters F K G hred d :=
    r.trans d.mulEquiv.symm.monoidHomCongrLeft
  have he : IsReductiveDuality F K G hred d e := by
    intro κ x
    exact DFunLike.congr_fun (hr κ) (d x)
  refine ⟨neutral_iff_of_torus F K G hred htor hinv d hd, e, he, ?_⟩
  intro e' he'
  apply MulEquiv.ext
  intro c
  have hquot : Function.Surjective (component ρ) := QuotientGroup.mk'_surjective _
  obtain ⟨κ, rfl⟩ := hquot c
  exact MonoidHom.ext fun x => (he' κ x).trans (he κ x).symm

private theorem naturality_of_invariant (hG : IsConnectedReductive G)
    (hinv : ReductiveInvariant.{u}) (H : GroupScheme (Spec (CommRingCat.of F)))
    (hH : IsConnectedReductive H) (f : G ⟶ H) : ReductiveNaturalityAt F K G hG H hH f := by
  intro d d' hd hd'
  let := d.commGroup
  let := d'.commGroup
  have comm (x : SchemeH1 F K G) :
      d' (schemeH1Map F K f x) = reductiveClassesMap F K hG hH f (d x) :=
    (((hinv F K).1 H hH).1 _).unique (hd' _) (((hinv F K).1 G hG).2.2 H hH f x _ (hd x))
  refine ⟨comm, ?_⟩
  intro x y
  apply d'.injective
  have mul (a b : SchemeH1 F K G) : d (a * b) = d a * d b := map_mul d.mulEquiv a b
  have mul' (a b : SchemeH1 F K H) : d' (a * b) = d' a * d' b := map_mul d'.mulEquiv a b
  rw [comm, mul, map_mul, mul', comm, comm]

end Assembly

/-- The natural reductive invariant and surjectivity give the class bijection.
Torus normalization and component duality give its pointed and character properties. -/
theorem reductiveDualityReduction : ReductiveDualityReductionStatement.{u} := by
  intro hcomp htor hinv hsurj F K _ _ _ _ _ _ _ G hG
  refine ⟨dualityAt_of_invariant F K G hG hcomp htor hinv hsurj, ?_⟩
  intro H hH f
  exact naturality_of_invariant F K G hG.isConnectedReductive hinv H hH.isConnectedReductive f

end Langlands.Endoscopy.LocalDuality
