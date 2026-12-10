import Langlands.AbelianScheme.ConnectedEtaleRationalHomDescentStatement
import Langlands.AbelianScheme.PolarizedAbelianSchemeEtaleDescentProof
import Langlands.AbelianScheme.PrimeToPIsogenyConstantDegree
import Langlands.AlgebraicGeometry.SmoothFieldRelativeDimensionDescent
import Langlands.Shimura.PEL.HarrisKottwitzTameConnectedCech

/-! # Descent of the polarized abelian scheme with fixed relative dimension -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.GroupScheme.Descent Langlands.Shimura.PEL
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

private theorem hasRelativeDimension_of_etale_baseChange {B S : Scheme.{0}} (q : S ⟶ B)
    [Etale q] [Surjective q] (A : AbelianScheme B) (g : ℕ)
    (hd : ((baseChange q).obj A).HasRelativeDimension g) : A.HasRelativeDimension g := by
  apply RationalIsoRelativeDimension.smoothOfRelativeDimension_of_fibres A.X.hom g
  intro x
  let t := B.fromSpecResidueField x
  let Z := (baseChange t).obj A
  let v : Limits.pullback q t ⟶ Spec (.of (B.residueField x)) := pullback.snd q t
  let w := pullback.fst q t
  let Y := (baseChange v).obj Z
  let i : (baseChange w).obj ((baseChange q).obj A) ≅ Y :=
    baseChangeSquareIso q t w v pullback.condition A
  have hw := hasRelativeDimension_baseChange ((baseChange q).obj A) g hd w
  have hY : Y.HasRelativeDimension g :=
    (rationalIsoRelativeDimension (Limits.pullback q t) _ _
      ((rationalization (Limits.pullback q t)).mapIso i) g).mp hw
  let : Etale v := inferInstanceAs (Etale (pullback.snd q t))
  let : Surjective v := inferInstanceAs (Surjective (pullback.snd q t))
  let Y' := Over.mk (Y.X.hom ≫ v)
  let π : Y' ⟶ Z.X := Over.homMk (pullback.fst Z.X.hom v) pullback.condition
  let : Etale π.left := inferInstanceAs (Etale (pullback.fst Z.X.hom v))
  let : Surjective π.left := inferInstanceAs (Surjective (pullback.fst Z.X.hom v))
  let : SmoothOfRelativeDimension g Y.X.hom := hY
  have hY' : SmoothOfRelativeDimension (g + 0) (Y.X.hom ≫ v) := inferInstance
  let : SmoothOfRelativeDimension g Y'.hom := by
    change SmoothOfRelativeDimension g (Y.X.hom ≫ v)
    rw [Nat.add_zero] at hY'
    exact hY'
  exact smooth_field_relativeDimension_etale_source_descent (B.residueField x) π g

private theorem degreeSquare_of_pullbackMap {B S : Scheme.{0}} (q : S ⟶ B) [Surjective q]
    (P : Prerequisites.{0}) {A : AbelianScheme B} (V : DualWitness A) (lam : A ⟶ V.dual P)
    (hi : IsIsogeny lam) {d : ℕ}
    (hd : HasDegreeSquare (V.pullbackMap P q (V.pullback P q) lam) d) : HasDegreeSquare lam d := by
  let J := V.baseChangeIso P q (V.pullback P q)
  change HasDegreeSquare ((baseChange q).map lam ≫ J.hom) d at hd
  have hs : HasDegreeSquare ((baseChange q).map lam) d :=
    (hasDegreeSquare_iso_iff ((baseChange q).map lam) (hi.baseChange q) (Iso.refl _) J d).mp
      (by simpa only [Iso.refl_hom, Category.id_comp] using hd)
  let : IsFinite (hom lam) := hi.1
  let : Flat (hom lam) := hi.2.1
  intro y
  obtain ⟨y', hy'⟩ := Surjective.surj (f := pullback.fst (V.dual P).X.hom q) y
  subst y
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ (hom_baseChange_isPullback q lam) y').symm.trans
    (hs y')

namespace TameInvariantModel

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}} {B S : Scheme.{0}} [IsLocallyNoetherian S]
    {s : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {u : B ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {W : TameLevel D p}
    {x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W}
    {q : S ⟶ B} (hq : q ≫ u = s)
    (M : TameInvariantModel x) (hcov : x.ConnectedOverlapCompatible hq)
    (hW : TameLevelSufficientlySmall D p W)
    [ConnectedSpace S] [IsLocallyNoetherian B] [Etale q] [Surjective q]

/-- Along a surjective étale morphism from a connected cover, the actual tame-invariant
model descends as a polarized abelian scheme of the prescribed dimension. Its polarization
still has prime-to-`p` degree and recovers the chosen polarization on the cover. -/
theorem exists_polarizedDescent (pol : M.RayPolarization) :
    ∃ (A₀ : AbelianScheme B) (V : DualWitness A₀) (lam₀ : A₀ ⟶ V.dual P)
      (e : (baseChange q).obj A₀ ≅ M.abelian),
      A₀.HasRelativeDimension (Module.finrank ℚ E * n ^ 2) ∧
      V.IsPolarization P lam₀ ∧ V.IsPrimeToPPolarization P p (homToHomP p lam₀) ∧
      Compatible (canonicalDatum q A₀.toGrp) (M.connectedTestIsos hq hcov hW).datum
        (groupHom e.hom) ∧
      DualWitness.transportMap P e (V.pullback P q) pol.dualWitness pol.hom =
        V.pullbackMap P q (V.pullback P q) lam₀ := by
  obtain ⟨A₀, V, lam₀, e, hlam, he, hpol⟩ := polarizedAbelianSchemeEtaleDescent P B S q
    M.abelian (M.connectedTestIsos hq hcov hW).datum pol.dualWitness pol.hom pol.isPolarization
    (polarizedEtaleDescentCompatible hq hcov hW pol)
  let g := Module.finrank ℚ E * n ^ 2
  have hdim : A₀.HasRelativeDimension g := hasRelativeDimension_of_etale_baseChange q A₀ g
    ((rationalIsoRelativeDimension S _ _ ((rationalization S).mapIso e) g).mpr
      M.prescribedRelativeDimension)
  obtain ⟨d, _, hd⟩ := pol.exists_pos_hasDegreeSquare
  let y := η[(pol.dualWitness.dual P).X].left (Classical.arbitrary S)
  have hc : (d ^ 2).Coprime p := by
    rw [← hd y]
    exact pol.isPrimeToP.2 y
  have ht : HasDegreeSquare (V.pullbackMap P q (V.pullback P q) lam₀) d := by
    rw [← hpol]
    exact (hasDegreeSquare_iso_iff pol.hom pol.isPolarization.1 e
      ((V.pullback P q).mapIso P pol.dualWitness e) d).mpr hd
  have hdeg := degreeSquare_of_pullbackMap q P V lam₀ hlam.1 ht
  have hp := V.isPrimeToPPolarization_homToHomP P p hlam
    ⟨hlam.1, fun z => by rw [hdeg z]; exact hc⟩
    (isPrimeToPQuasiIsogeny_of_hasConstantDegree hlam.1 hdeg hc)
  exact ⟨A₀, V, lam₀, e, hdim, hlam, hp, he, hpol⟩

end TameInvariantModel

#print axioms hasRelativeDimension_of_etale_baseChange
#print axioms degreeSquare_of_pullbackMap
#print axioms TameInvariantModel.exists_polarizedDescent

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
