import Langlands.Representation.CuspidalSupport.BernsteinCuspidalDataVarietyStatements
import Langlands.Representation.CuspidalSupport.BernsteinSupercuspidalInductionBoundsStatement
import Langlands.Representation.CuspidalSupport.BernsteinComponentWeylGroup
import Langlands.Representation.CuspidalSupport.BernsteinCenterFunctionsBasics
import Langlands.Representation.Aubert.General.RationalStandardInductionNonzero
import Langlands.Representation.Smooth.RenardIrreducibleExistenceProof
import Langlands.Representation.Filtration.SimpleSubquotientFactorProof
import Langlands.Representation.Filtration.MultiplicityAdditivityProof
import Langlands.Representation.Classification.SupercuspidalSupport
import Langlands.Representation.Exponents.FiniteNormalizerRepresentatives
import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.Global.AdelicRestrictionSplitCentreCanonical

/-! # Renard VI.7.1, Proposition, from finite length of cuspidal induction

Surjectivity of the cuspidal support map holds unconditionally: the induction of a cuspidal
datum is nonzero (`nontrivial_bernsteinInduction`, module `BernsteinCenterFunctionsBasics`), so
it has an irreducible subquotient. The finite-fibre clause is reduced to finite length of the
inductions of all cuspidal data: up to isomorphism only finitely many inductions occur among the
data associated to a fixed datum, and a representation of finite length has finitely many
irreducible subquotients up to isomorphism.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.SmoothRep

universe uK uG uV

variable {k : Type uK} [Field k] {G : Type uG} [Group G] [TopologicalSpace G]

/-- Given a composition series of `A`, finitely many representations represent every
irreducible subquotient of `A` up to isomorphism. -/
theorem exists_irreducibleSubquotient_representatives (A : SmoothRep.{uK, uG, uV} k G)
    {r : ℕ} (s : ObjectRepFiltration (Rep.of A.representation) r) (hs : s.HasSimpleFactors) :
    ∃ (n : ℕ) (π₀ : Fin n → SmoothRep.{uK, uG, uV} k G),
      ∀ π : SmoothRep.{uK, uG, uV} k G, π.IsIrreducible → IsSubquotient π A →
        ∃ t, Nonempty (π ≅ π₀ t) := by
  classical
  let Q : Fin r → Prop := fun j => ∃ D : SmoothRep.{uK, uG, uV} k G,
    Nonempty (D.representation.Equiv (s.gradedRepresentation j).ρ)
  refine ⟨r, fun j => if h : Q j then h.choose else A, ?_⟩
  rintro π hπ ⟨S, U, ⟨e⟩⟩
  obtain ⟨j, ⟨f⟩⟩ := simpleSubquotientFactor k G A r s hs π S U hπ ⟨equivOfIso e⟩
  have hj : Q j := ⟨π, ⟨f⟩⟩
  refine ⟨j, ?_⟩
  beta_reduce
  simp only [hj, ↓reduceDIte]
  obtain ⟨g⟩ := hj.choose_spec
  exact ⟨mkIso (f.trans g.symm)⟩

/-- A representation of finite length has finitely many irreducible subquotients up to
isomorphism. -/
theorem exists_irreducibleSubquotient_representatives_of_hasFiniteLength
    (A : SmoothRep.{uK, uG, uV} k G) (hA : A.HasFiniteLength) :
    ∃ (n : ℕ) (π₀ : Fin n → SmoothRep.{uK, uG, uV} k G),
      ∀ π : SmoothRep.{uK, uG, uV} k G, π.IsIrreducible → IsSubquotient π A →
        ∃ t, Nonempty (π ≅ π₀ t) := by
  obtain ⟨r, s, hs⟩ := MultiplicityAdditivityProof.exists_series (A := Rep.of A.representation) hA
  exact exists_irreducibleSubquotient_representatives A s hs

end Langlands.SmoothRep

namespace Langlands.CuspidalSupport.FibreReduction

/-- Finitely many finite lists, indexed by a finite type, combine into one finite list. -/
theorem exists_fin_cover {Idx : Type*} {X : Type*} {Y : Type*} [Finite Idx] (R : Y → X → Prop)
    (S : Idx → Y → Prop) (h : ∀ x, ∃ (n : ℕ) (f : Fin n → X), ∀ y, S x y → ∃ t, R y (f t)) :
    ∃ (n : ℕ) (f : Fin n → X), ∀ x y, S x y → ∃ t, R y (f t) := by
  classical
  choose n f hf using h
  have : Fintype Idx := Fintype.ofFinite Idx
  let e := Fintype.equivFin (Σ x, Fin (n x))
  refine ⟨Fintype.card (Σ x, Fin (n x)), fun k => f (e.symm k).1 (e.symm k).2, ?_⟩
  intro x y hy
  obtain ⟨t, ht⟩ := hf x y hy
  refine ⟨e ⟨x, t⟩, ?_⟩
  have he : e.symm (e ⟨x, t⟩) = ⟨x, t⟩ := e.symm_apply_apply _
  beta_reduce
  rw [he]
  exact ht

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance instFibreReductionTop (M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine M.X.left] : TopologicalSpace (GroupScheme.rationalPoints M) :=
  rationalPointTopology F M.X

variable {G H K : GroupScheme (Spec (CommRingCat.of F))}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Two conjugacies from `j` to a monomorphism `k` whose points differ on the right by a
point of the source differ by the corresponding inner automorphism of the source. -/
theorem iso_hom_eq_of_point_eq {j : H ⟶ G} {k : K ⟶ G} (hk : Mono k.hom.hom)
    (c c' : RationalLeviConjugacy j k) (m : GroupScheme.rationalPoints H)
    (h : c.point = c'.point * GroupScheme.rationalPoints.map j m) :
    c.iso.hom = (H.innerIso m).hom ≫ c'.iso.hom := by
  have : Mono k := ⟨fun f g hfg => Grp.hom_ext _ _ ((cancel_mono k.hom.hom).1 (by
    have := congrArg (fun φ => φ.hom.hom) hfg
    simpa only [Grp.comp_hom_hom] using this))⟩
  rw [← cancel_mono k, ← c.commutes, Category.assoc, ← c'.commutes, h,
    G.innerIso_mul_hom, ← Category.assoc,
    show j ≫ (G.innerIso (GroupScheme.rationalPoints.map j m)).hom = (H.innerIso m).hom ≫ j from
      (GroupScheme.innerIso_hom_comp j m).symm, Category.assoc]

/-- Given finitely many normalizer representatives for the self-conjugacies of `j`, the
transports `ρ^{c⁻¹}` of a representation `ρ` of `H(F)` along the conjugacies `c` from `j` to a
monomorphism `k` fall into finitely many isomorphism classes. -/
theorem exists_pullback_symm_representatives [IsAffine H.X.left] [IsAffine K.X.left]
    (j : H ⟶ G) (k : K ⟶ G) (hk : Mono k.hom.hom)
    (hN : ∃ (n : ℕ) (g : Fin n → GroupScheme.rationalPoints G),
      ∀ (w : GroupScheme.rationalPoints G) (φ : H ≅ H),
        φ.hom ≫ j = j ≫ (G.innerIso w).hom →
          ∃ (t : Fin n) (m : GroupScheme.rationalPoints H),
            w = g t * GroupScheme.rationalPoints.map j m)
    (A : SmoothRep.{0, uF, uV} ℂ (GroupScheme.rationalPoints H)) :
    ∃ (n : ℕ) (B : Fin n → SmoothRep.{0, uF, uV} ℂ (GroupScheme.rationalPoints K)),
      ∀ c : RationalLeviConjugacy j k, ∃ t, Nonempty (rationalIsoPullback c.iso.symm A ≅ B t) := by
  classical
  by_cases h0 : Nonempty (RationalLeviConjugacy j k)
  · obtain ⟨c₀⟩ := h0
    obtain ⟨n, g, hg⟩ := hN
    let Q : Fin n → RationalLeviConjugacy j k → Prop := fun t c =>
      ∃ m, c₀.point⁻¹ * c.point = g t * GroupScheme.rationalPoints.map j m
    refine ⟨n, fun t => if h : ∃ c, Q t c then rationalIsoPullback h.choose.iso.symm A
      else rationalIsoPullback c₀.iso.symm A, fun c => ?_⟩
    obtain ⟨t, m, hm⟩ := hg (c.trans c₀.symm).point (c.trans c₀.symm).iso
      (c.trans c₀.symm).commutes.symm
    have hQ : ∃ c', Q t c' := ⟨c, m, hm⟩
    refine ⟨t, ?_⟩
    beta_reduce
    simp only [hQ, ↓reduceDIte]
    obtain ⟨m', hm'⟩ := hQ.choose_spec
    set c' := hQ.choose
    have hpt : c.point = c'.point * GroupScheme.rationalPoints.map j (m'⁻¹ * m) := by
      have e₁ : c.point = c₀.point * (g t * GroupScheme.rationalPoints.map j m) := by
        rw [← show c₀.point⁻¹ * c.point = g t * GroupScheme.rationalPoints.map j m from hm,
          mul_inv_cancel_left]
      have e₂ : c'.point = c₀.point * (g t * GroupScheme.rationalPoints.map j m') := by
        rw [← hm', mul_inv_cancel_left]
      rw [e₁, e₂, map_mul, map_inv]
      group
    set u₀ := m'⁻¹ * m
    have hc := iso_hom_eq_of_point_eq hk c c' u₀ hpt
    have key : ∀ x, GroupScheme.rationalPoints.map c.iso.hom x =
        GroupScheme.rationalPoints.map c'.iso.hom (u₀ * x * u₀⁻¹) := by
      intro x
      change x ≫ c.iso.hom.hom.hom = (u₀ * x * u₀⁻¹) ≫ c'.iso.hom.hom.hom
      rw [hc, Grp.comp_hom_hom, ← Category.assoc]
      congr 1
      exact congrFun (congrArg DFunLike.coe (GroupScheme.rationalPoints_map_innerIso u₀)) x
    have hy : ∀ y, GroupScheme.rationalPoints.map c.iso.symm.hom y =
        u₀⁻¹ * GroupScheme.rationalPoints.map c'.iso.symm.hom y * u₀⁻¹⁻¹ := by
      intro y
      set x := rationalPointIso c.iso.symm y with hx
      have hxy : rationalPointIso c.iso x = y := by
        have := rationalPointIso_symm_apply_apply c.iso.symm y
        rwa [Iso.symm_symm_eq] at this
      have h₁ : rationalPointIso c'.iso (u₀ * x * u₀⁻¹) = y := by
        rw [← hxy]
        exact (key x).symm
      have h₂ : rationalPointIso c'.iso.symm y = u₀ * x * u₀⁻¹ := by
        rw [← h₁, rationalPointIso_symm_apply_apply]
      change x = u₀⁻¹ * rationalPointIso c'.iso.symm y * u₀⁻¹⁻¹
      rw [h₂]
      group
    obtain ⟨p⟩ := ComponentWeyl.pullback_iso_of_conj c.iso.symm c'.iso.symm u₀⁻¹ hy A
    exact ⟨p.symm⟩
  · exact ⟨0, Fin.elim0, fun c => (h0 ⟨c⟩).elim⟩

/-- Class-function form of `exists_pullback_symm_representatives`: conjugacies with the same
class give isomorphic transports. -/
theorem exists_pullback_symm_classes [IsAffine H.X.left] [IsAffine K.X.left]
    (j : H ⟶ G) (k : K ⟶ G) (hk : Mono k.hom.hom)
    (hN : ∃ (n : ℕ) (g : Fin n → GroupScheme.rationalPoints G),
      ∀ (w : GroupScheme.rationalPoints G) (φ : H ≅ H),
        φ.hom ≫ j = j ≫ (G.innerIso w).hom →
          ∃ (t : Fin n) (m : GroupScheme.rationalPoints H),
            w = g t * GroupScheme.rationalPoints.map j m)
    (A : SmoothRep.{0, uF, uV} ℂ (GroupScheme.rationalPoints H)) :
    ∃ (n : ℕ) (cls : RationalLeviConjugacy j k → Fin n), ∀ c c', cls c = cls c' →
      Nonempty (rationalIsoPullback c.iso.symm A ≅ rationalIsoPullback c'.iso.symm A) := by
  obtain ⟨n, B, hB⟩ := exists_pullback_symm_representatives j k hk hN A
  choose cls hcls using hB
  refine ⟨n, cls, fun c c' h => ?_⟩
  obtain ⟨p⟩ := hcls c
  obtain ⟨p'⟩ := hcls c'
  rw [h] at p
  exact ⟨p ≪≫ p'.symm⟩

/-- Two representations of `K` whose transports along `e₁` and `e₂` are both isomorphic to `A`
are isomorphic, provided the transports of `A` back along `e₁⁻¹` and `e₂⁻¹` are isomorphic. -/
theorem nonempty_iso_of_pullback_symm [IsAffine H.X.left] [IsAffine K.X.left] (e₁ e₂ : H ≅ K)
    (A : SmoothRep.{0, uF, uV} ℂ (GroupScheme.rationalPoints H))
    (ρ ρ' : SmoothRep.{0, uF, uV} ℂ (GroupScheme.rationalPoints K))
    (f : A ≅ rationalIsoPullback e₁ ρ) (f' : A ≅ rationalIsoPullback e₂ ρ')
    (p : rationalIsoPullback e₁.symm A ≅ rationalIsoPullback e₂.symm A) : Nonempty (ρ ≅ ρ') := by
  have q₁ : rationalIsoPullback e₁.symm (rationalIsoPullback e₁ ρ) ≅ ρ :=
    rationalIsoPullbackCancelIso e₁.symm ρ
  have q₂ : rationalIsoPullback e₂.symm (rationalIsoPullback e₂ ρ') ≅ ρ' :=
    rationalIsoPullbackCancelIso e₂.symm ρ'
  exact ⟨((SmoothRep.pullbackFunctor (rationalPointIso e₁.symm)).mapIso f ≪≫ q₁).symm ≪≫ p ≪≫
    (SmoothRep.pullbackFunctor (rationalPointIso e₂.symm)).mapIso f' ≪≫ q₂⟩

end Langlands.CuspidalSupport.FibreReduction

namespace Langlands.CuspidalSupport

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

local instance bernsteinFibreAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance bernsteinFibreAmbientTopology : TopologicalSpace (rationalPoints G) :=
  pointTopology
local instance bernsteinFibreLeviClosedImmersion (I : Finset (SimpleRoot i ν)) :
    IsClosedImmersion (Standard.leviHom i ν (rootSet i ν I)).hom.hom.left :=
  Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I)
local instance bernsteinFibreLeviAffine (I : Finset (SimpleRoot i ν)) :
    IsAffine (bernsteinLeviScheme i ν I).X.left :=
  isAffine_of_isAffineHom (Standard.leviHom i ν (rootSet i ν I)).hom.hom.left
local instance bernsteinFibreLeviFiniteType (I : Finset (SimpleRoot i ν)) :
    LocallyOfFiniteType (bernsteinLeviScheme i ν I).X.hom := by
  rw [← (Standard.leviHom i ν (rootSet i ν I)).hom.hom.w]
  infer_instance
local instance bernsteinFibreLeviTopology (I : Finset (SimpleRoot i ν)) :
    TopologicalSpace (rationalPoints (bernsteinLeviScheme i ν I)) :=
  rationalPointTopology F (bernsteinLeviScheme i ν I).X

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  (family : BernsteinStandardFamily i ν)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- Surjectivity of the cuspidal support map: every cuspidal datum is the cuspidal support of
some irreducible representation. -/
theorem exists_isBernsteinCuspidalSupport (a : BernsteinCuspidalDatum.{uF, uV} i ν family) :
    ∃ π, IsBernsteinCuspidalSupport i ν family a π := by
  have := nontrivial_bernsteinInduction i ν family a
  obtain ⟨B, hB, hsub⟩ :=
    SmoothRep.RenardIrreducibleExistence.exists_irreducible_subquotient
      (bernsteinInduction i ν family a)
  exact ⟨B, hB, hsub⟩

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyCompactSpace (rationalPoints G)]
  [NonarchimedeanGroup (rationalPoints G)] in
include family in
/-- Finitely many normalizer representatives for the self-conjugacies of a standard Levi. -/
theorem exists_normalizer_representatives (I : Finset (SimpleRoot i ν)) :
    ∃ (n : ℕ) (g : Fin n → rationalPoints G),
      ∀ (w : rationalPoints G) (φ : bernsteinLeviScheme i ν I ≅ bernsteinLeviScheme i ν I),
        φ.hom ≫ Standard.leviHom i ν (rootSet i ν I) =
            Standard.leviHom i ν (rootSet i ν I) ≫ (G.innerIso w).hom →
          ∃ (t : Fin n) (m : rationalPoints (bernsteinLeviScheme i ν I)),
            w = g t * rationalPoints.map (Standard.leviHom i ν (rootSet i ν I)) m := by
  have hjc : IsClosedSubgroup (Standard.leviHom i ν (rootSet i ν I)) :=
    Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I)
  have hM : IsConnectedReductive (bernsteinLeviScheme i ν I) :=
    standardLeviScheme_isConnectedReductive i ν standardCocharacter dynamicCentralizerReductive
      family.connectedReductive family.maximalSplitTorus family.genericCocharacter I
  have : IsAffineHom (bernsteinLeviScheme i ν I).X.hom := hM.isAffineHom
  obtain ⟨A, a₀, ha⟩ := exists_isSplitComponent (bernsteinLeviScheme i ν I)
  obtain ⟨⟨ζ, hζ⟩, hcompare⟩ := standardCocharacter F G family.connectedReductive T i
    family.maximalSplitTorus ν family.genericCocharacter (rootSet i ν I)
    (rootSet_subset i ν I)
  have hjrep := Standard.isRepresentedBy_leviHom i ν (rootSet i ν I)
  rw [(hcompare ζ hζ).2.1] at hjrep
  have hZ := ha.torusCentralizer_comp_eq_of_dynamicCentralizer
    (CommGroupScheme.groupHom ζ ≫ i) hjrep
  obtain ⟨n, g, -, hN⟩ := ha.exists_finite_normalizer_representatives hjc hZ
  exact ⟨n, g, hN⟩

omit [LocallyOfFiniteType G.X.hom] in
/-- Two data on the same Levi, associated to `a` through conjugacies of the same class, have
isomorphic inductions. -/
theorem nonempty_bernsteinInduction_iso_of_class (a : BernsteinCuspidalDatum.{uF, uV} i ν family)
    {n : Finset (SimpleRoot i ν) → ℕ}
    (cls : ∀ J, RationalLeviConjugacy (Standard.leviHom i ν (rootSet i ν a.roots))
      (Standard.leviHom i ν (rootSet i ν J)) → Fin (n J))
    (hcls : ∀ J c c', cls J c = cls J c' →
      Nonempty (rationalIsoPullback c.iso.symm a.representation ≅
        rationalIsoPullback c'.iso.symm a.representation))
    (b b' : BernsteinCuspidalDatum.{uF, uV} i ν family) (hroots : b.roots = b'.roots)
    (c : RationalLeviConjugacy (Standard.leviHom i ν (rootSet i ν a.roots))
      (Standard.leviHom i ν (rootSet i ν b.roots)))
    (c' : RationalLeviConjugacy (Standard.leviHom i ν (rootSet i ν a.roots))
      (Standard.leviHom i ν (rootSet i ν b'.roots)))
    (e : a.representation ≅ rationalIsoPullback c.iso b.representation)
    (e' : a.representation ≅ rationalIsoPullback c'.iso b'.representation)
    (hval : (cls b.roots c : ℕ) = cls b'.roots c') :
    Nonempty (bernsteinInduction i ν family b ≅ bernsteinInduction i ν family b') := by
  obtain ⟨J, ρ, hirr, hcusp⟩ := b
  obtain ⟨J', ρ', hirr', hcusp'⟩ := b'
  change J = J' at hroots
  subst hroots
  obtain ⟨p⟩ := hcls J c c' (Fin.ext hval)
  obtain ⟨f⟩ := FibreReduction.nonempty_iso_of_pullback_symm
    (H := bernsteinLeviScheme i ν a.roots) (K := bernsteinLeviScheme i ν J)
    c.iso c'.iso a.representation ρ ρ' e e' p
  exact ⟨(normalizedInductionFunctor (family.decomposition J) (family.closedUnipotent J)).mapIso
    ((SmoothRep.pullbackFunctor (leviRationalPointHomeomorph i ν J).symm).mapIso f)⟩

/-- Up to isomorphism, only finitely many inductions occur among the data associated to a
fixed cuspidal datum. -/
theorem exists_associated_induction_representatives
    (a : BernsteinCuspidalDatum.{uF, uV} i ν family) :
    ∃ (N : ℕ) (β : Fin N → BernsteinCuspidalDatum.{uF, uV} i ν family),
      ∀ b, AreBernsteinCuspidalDataAssociated i ν family a b →
        ∃ t, Nonempty (bernsteinInduction i ν family b ≅ bernsteinInduction i ν family (β t)) := by
  classical
  have hN := exists_normalizer_representatives i ν family a.roots
  have hcls : ∀ J : Finset (SimpleRoot i ν), ∃ (n : ℕ)
      (cls : RationalLeviConjugacy (Standard.leviHom i ν (rootSet i ν a.roots))
        (Standard.leviHom i ν (rootSet i ν J)) → Fin n),
      ∀ c c', cls c = cls c' →
        Nonempty (rationalIsoPullback c.iso.symm a.representation ≅
          rationalIsoPullback c'.iso.symm a.representation) := fun J =>
    FibreReduction.exists_pullback_symm_classes (H := bernsteinLeviScheme i ν a.roots)
      (K := bernsteinLeviScheme i ν J) _ _ (Over.mono_of_mono_left _) hN a.representation
  choose n cls hcls using hcls
  have : Finite (SimpleRoot i ν) := family.finiteSimpleRoots
  obtain ⟨N, β, hβ⟩ := FibreReduction.exists_fin_cover (Idx := Finset (SimpleRoot i ν))
    (fun b β => Nonempty (bernsteinInduction i ν family b ≅ bernsteinInduction i ν family β))
    (fun J b => b.roots = J ∧ AreBernsteinCuspidalDataAssociated i ν family a b) (fun J => by
      let P : Fin (n J) → BernsteinCuspidalDatum.{uF, uV} i ν family → Prop := fun t b =>
        b.roots = J ∧ ∃ c : RationalLeviConjugacy (Standard.leviHom i ν (rootSet i ν a.roots))
          (Standard.leviHom i ν (rootSet i ν b.roots)),
          Nonempty (a.representation ≅ rationalIsoPullback c.iso b.representation) ∧
            (cls b.roots c : ℕ) = t
      refine ⟨n J, fun t => if h : ∃ b, P t b then h.choose else a, ?_⟩
      rintro b ⟨hJ, c, ⟨e⟩⟩
      let t : Fin (n J) := ⟨cls b.roots c, hJ ▸ (cls b.roots c).isLt⟩
      have hP : ∃ b', P t b' := ⟨b, hJ, c, ⟨e⟩, rfl⟩
      refine ⟨t, ?_⟩
      beta_reduce
      simp only [hP, ↓reduceDIte]
      obtain ⟨hJ', c', ⟨e'⟩, ht'⟩ := hP.choose_spec
      exact nonempty_bernsteinInduction_iso_of_class i ν family a cls hcls b hP.choose
        (hJ.trans hJ'.symm) c c' e e' ht'.symm)
  exact ⟨N, β, fun b hb => hβ b.roots b ⟨rfl, hb⟩⟩

/-- Finite fibres of the cuspidal support map, given composition series of the inductions of
all cuspidal data. -/
theorem finiteFibre_of_compositionSeries
    (hfl : ∀ b : BernsteinCuspidalDatum.{uF, uV} i ν family, ∃ (r : ℕ)
      (s : ObjectRepFiltration (SmoothRep.toRep.obj (bernsteinInduction i ν family b)) r),
      s.HasSimpleFactors)
    (a : BernsteinCuspidalDatum.{uF, uV} i ν family) :
    ∃ (n : ℕ) (π₀ : Fin n → SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G)),
      ∀ (b : BernsteinCuspidalDatum.{uF, uV} i ν family)
        (π : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G)),
        AreBernsteinCuspidalDataAssociated i ν family a b →
        IsBernsteinCuspidalSupport i ν family b π →
          ∃ k, Nonempty (π ≅ π₀ k) := by
  obtain ⟨N, β, hβ⟩ := exists_associated_induction_representatives i ν family a
  obtain ⟨n, π₀, hπ₀⟩ := FibreReduction.exists_fin_cover (Idx := Fin N)
    (fun (π π' : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G)) => Nonempty (π ≅ π'))
    (fun t π => π.IsIrreducible ∧ SmoothRep.IsSubquotient π (bernsteinInduction i ν family (β t)))
    (fun t => by
      obtain ⟨r, s, hs⟩ := hfl (β t)
      obtain ⟨n, π₀, h⟩ :=
        SmoothRep.exists_irreducibleSubquotient_representatives (bernsteinInduction i ν family (β t)) s hs
      exact ⟨n, π₀, fun π hπ => h π hπ.1 hπ.2⟩)
  refine ⟨n, π₀, fun b π hab hπ => ?_⟩
  obtain ⟨t, ⟨e⟩⟩ := hβ b hab
  exact hπ₀ t π ⟨hπ.1, hπ.2.of_iso_right e⟩

end Langlands.CuspidalSupport

namespace Langlands.CuspidalSupport

universe uF uV

/-- Renard VI.7.1, Proposition, from the length bound of Renard VI.5.4: the bound supplies a
composition series of the induction of every cuspidal datum. -/
theorem bernsteinCuspidalSupportFiniteFibre_of_inductionBounds
    (h : BernsteinSupercuspidalInductionBoundsStatement.{uF, max uF uV}) :
    BernsteinCuspidalSupportFiniteFibreStatement.{uF, uV} := by
  intro F _ _ _ _ G _ _ T i ν _ _ family a
  refine ⟨exists_isBernsteinCuspidalSupport i ν family a,
    finiteFibre_of_compositionSeries i ν family (fun b => ?_) a⟩
  obtain ⟨n, -, s, hs⟩ := (h F G T i ν family).1 b
  exact ⟨n, s, hs⟩

end Langlands.CuspidalSupport
