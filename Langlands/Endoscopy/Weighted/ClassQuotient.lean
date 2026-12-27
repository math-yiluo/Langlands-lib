import Langlands.Endoscopy.Weighted.ClassTorus
import Langlands.Endoscopy.TwistedTransferFactor.TorusQuotientProof
import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity

/-! # Semisimple class transport from invariant characters -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted
open OrbitalTranslation TwistedTransferFactor

universe u v
variable {K : Type v} [Field K] {I J : Type} [Fintype J]

namespace ShiftCoordinates
variable (B : ShiftCoordinates K I) (B' : ShiftCoordinates K J) (D : J → I → ℤ)

/-- Character pullback with matrix `D` in the two chosen bases. -/
def matrixPull : characterLattice B'.T →+ characterLattice B.T where
  toFun χ := B.coord.symm (pullChar D (B'.coord χ))
  map_zero' := by
    rw [map_zero, show pullChar D 0 = 0 by ext i; simp [pullChar], map_zero]
  map_add' χ ψ := by
    rw [map_add B'.coord, ← map_add B.coord.symm]
    apply congrArg B.coord.symm
    funext i
    simp [pullChar, mul_add, Finset.sum_add_distrib]

/-- Realize the matrix on split tori. -/
def matrixMap : B.T.toGrp ⟶ B'.T.toGrp :=
  CommGroupScheme.groupHom (B'.split.homOfCharacterMap (B.matrixPull B' D))

theorem matrixMap_pull (χ : characterLattice B'.T) :
    B.coord (characterLattice.comapHom (B.matrixMap B' D) χ) = pullChar D (B'.coord χ) := by
  change B.coord (B'.split.homOfCharacterMap (B.matrixPull B' D) ≫ χ) = _
  rw [IsSplitTorus.homOfCharacterMap_comp]
  exact B.coord.apply_symm_apply _

end ShiftCoordinates

variable {G : GroupScheme (Spec (CommRingCat.of K))}
  {A : CommGroupScheme (Spec (CommRingCat.of K))} {θ : G ≅ G}
  {H Y : Type*} [Group H] {Q : TwistedSpace H Y}

/-- Input on the invariant character lattice. The target Weyl generators
act by scheme automorphisms of the torus `U`. -/
structure ClassQuotient (A : CommGroupScheme (Spec (CommRingCat.of K))) (θ : G ≅ G)
    (Q : TwistedSpace H Y) where
  T : CommGroupScheme (Spec (CommRingCat.of K))
  U : CommGroupScheme (Spec (CommRingCat.of K))
  split : IsSplitTorus T.toGrp
  split' : IsSplitTorus U.toGrp
  j : T.toGrp ⟶ G
  k : A.toGrp ⟶ T.toGrp
  τ : T ≅ T
  stable : j ≫ θ.hom = CommGroupScheme.groupHom τ.hom ≫ j
  fixed : k ≫ CommGroupScheme.groupHom τ.hom = k
  lattice : characterLattice U →+ characterLattice T
  invariants : InvariantLatticeMap τ lattice
  incl : rationalPoints U.toGrp →* H
  origin : Y
  generators : Set (U.toGrp ≅ U.toGrp)
  orbit : ∀ x y, Q.IsConjugate ⊤ (Q.left (incl x) origin) (Q.left (incl y) origin) →
    ∃ w ∈ Submonoid.closure (rationalPoints.mapEquiv '' generators), w x = y

namespace ClassQuotient
variable [IsAlgClosed K] (D : ClassQuotient A θ Q)

/-- The quotient homomorphism determined by the invariant characters. -/
def quotient : D.T ⟶ D.U := D.split'.homOfCharacterMap D.lattice

private theorem quotient_spec :
    Function.Surjective (rationalPoints.map (CommGroupScheme.groupHom D.quotient)) ∧
    ∀ x, rationalPoints.map (CommGroupScheme.groupHom D.quotient) x = 1 →
      ∃ r, x = r / rationalPoints.map (CommGroupScheme.groupHom D.τ.hom) r := by
  obtain ⟨ξ, ⟨hξ, _, _, onto, ker⟩, _⟩ := torusQuotient D.T D.U D.split D.split'
    D.τ D.lattice D.invariants
  have he : ξ = D.quotient := D.split'.eq_homOfCharacterMap _ hξ
  subst ξ
  refine ⟨onto, fun x hx => ?_⟩
  simpa only [div_eq_mul_inv] using (ker x).mp hx

/-- The torus and its target parameters over the geometric field. -/
def chart : ClassTorus A θ Q where
  T := D.T
  U := D.U
  j := D.j
  k := D.k
  τ := CommGroupScheme.toGrpIso D.τ
  stable := D.stable
  fixed := D.fixed
  ξ := CommGroupScheme.groupHom D.quotient
  kernel := D.quotient_spec.2
  incl := D.incl
  origin := D.origin
  generators := rationalPoints.mapEquiv '' D.generators
  orbit := D.orbit

omit [IsAlgClosed K] in
private theorem map_ext {T U : CommGroupScheme (Spec (CommRingCat.of K))}
    (hU : IsSplitTorus U.toGrp) {f g : T.toGrp ⟶ U.toGrp}
    (h : ∀ χ, characterLattice.comapHom f χ = characterLattice.comapHom g χ) : f = g := by
  have e : (Additive.ofMul f : T ⟶ U) = Additive.ofMul g := hU.hom_ext_of_characters h
  exact congrArg Additive.toMul e

omit [IsAlgClosed K] in
private theorem pull_comp {T U V : CommGroupScheme (Spec (CommRingCat.of K))}
    (f : T.toGrp ⟶ U.toGrp) (g : U.toGrp ⟶ V.toGrp) (χ : characterLattice V) :
    characterLattice.comapHom (f ≫ g) χ =
      characterLattice.comapHom f (characterLattice.comapHom g χ) :=
  Category.assoc (Additive.ofMul f : T ⟶ U) (Additive.ofMul g : U ⟶ V) χ

omit [IsAlgClosed K] in
theorem quotient_pull (χ : characterLattice D.U) :
    characterLattice.comapHom (CommGroupScheme.groupHom D.quotient) χ = D.lattice χ :=
  D.split'.homOfCharacterMap_comp D.lattice χ

/-- A lift of a generator is tested on the invariant lattice. -/
def Lifts : Prop :=
  ∀ w ∈ D.generators, ∃ (v : D.T.toGrp ≅ D.T.toGrp) (n : rationalPoints G),
    (D.k ≫ D.j) ≫ (G.innerIso n).hom = D.k ≫ D.j ∧ rationalPoints.map θ.hom n = n ∧
    D.j ≫ (G.innerIso n).hom = v.hom ≫ D.j ∧
    ∀ χ, characterLattice.comapHom v.hom (D.lattice χ) = D.lattice (characterLattice.comapHom w.hom χ)

theorem generatorLifts (h : D.Lifts) : D.chart.GeneratorLifts := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨v, n, hn, hθ, hj, hv⟩ := h w hw
  refine ⟨v, n, hn, hθ, hj, fun t => ?_⟩
  have e : v.hom ≫ CommGroupScheme.groupHom D.quotient =
      CommGroupScheme.groupHom D.quotient ≫ w.hom := by
    apply map_ext D.split'
    intro χ
    rw [pull_comp, pull_comp, D.quotient_pull, D.quotient_pull, hv]
  change rationalPoints D.T.toGrp at t
  change rationalPoints.map (CommGroupScheme.groupHom D.quotient) (rationalPoints.map v.hom t) =
    rationalPoints.map w.hom (rationalPoints.map (CommGroupScheme.groupHom D.quotient) t)
  have he := congrArg (fun f : D.T.toGrp ⟶ D.U.toGrp => rationalPoints.map f t) e
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using he

variable {X C Z : Type*} [TopologicalSpace X] [TopologicalSpace C]
  [TopologicalSpace Z] [T2Space Z] {basePt : X → Y} (E : StableProjection Q basePt C)

omit [IsAlgClosed K] in
/-- A continuous invariant separating semisimple conjugacy classes is
constant on each fibre of the stable projection, by the closure condition. -/
theorem conjugate_of_fibre (p : X → Z) (hp : Continuous p)
    (sep : ∀ x y : E.ss, p x.val = p y.val ↔ Q.IsConjugate ⊤ (basePt x.val) (basePt y.val))
    {x y : E.ss} (he : E.π x = E.π y) : Q.IsConjugate ⊤ (basePt x.val) (basePt y.val) := by
  apply (sep x y).mp
  have closed : IsClosed {z : X × X | p z.1 = p z.2} :=
    isClosed_eq (hp.comp continuous_fst) (hp.comp continuous_snd)
  refine closure_minimal ?_ closed ((E.stable x y).mp he)
  rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
  exact (sep ⟨a, E.sub ha⟩ ⟨b, E.sub hb⟩).mpr hab

/-- Choose one source torus parameter per stable class by first moving a
target point to the torus coset, then using surjectivity of the quotient. -/
theorem representatives (p : X → Z) (hp : Continuous p)
    (sep : ∀ x y : E.ss, p x.val = p y.val ↔ Q.IsConjugate ⊤ (basePt x.val) (basePt y.val))
    (toral : ∀ x : E.ss, ∃ u, Q.IsConjugate ⊤ (basePt x.val) (Q.left (D.incl u) D.origin)) :
    ∃ s : C → rationalPoints D.T.toGrp, ∀ x : E.ss,
      Q.IsConjugate ⊤ (basePt x.val) (D.chart.param (s (E.π x))) := by
  have aux (c : C) : ∃ t : rationalPoints D.T.toGrp, ∀ x : E.ss, E.π x = c →
      Q.IsConjugate ⊤ (basePt x.val) (D.chart.param t) := by
    obtain ⟨y, rfl⟩ := E.quotient.surjective c
    obtain ⟨u, hu⟩ := toral y
    obtain ⟨t, rfl⟩ := D.quotient_spec.1 u
    exact ⟨t, fun _ hx => MatchingFibresCount.isConjugate_trans Q
      (conjugate_of_fibre E p hp sep hx) hu⟩
  choose s hs using aux
  exact ⟨s, fun x => hs _ x rfl⟩

variable {F : Type u} [Field F] [TopologicalSpace F] [Fintype I]
  {B : ShiftCoordinates K I} (V : ClassQuotient B.T θ Q)

omit [IsAlgClosed K] [Fintype I] in
theorem center_square (B' : ShiftCoordinates K J) (j' : B'.T.toGrp ⟶ V.U.toGrp)
    (m : J → I → ℤ) (compat : ∀ χ, B.coord (characterLattice.comapHom V.k (V.lattice χ)) =
      pullChar m (B'.coord (characterLattice.comapHom j' χ))) :
    V.k ≫ CommGroupScheme.groupHom V.quotient = B.matrixMap B' m ≫ j' := by
  apply map_ext V.split'
  intro χ
  apply B.coord.injective
  rw [pull_comp, pull_comp, V.quotient_pull, B.matrixMap_pull, compat]

open Langlands.GroupScheme.RelativeRoot in
/-- Construct the semisimple representatives and the geometric central
action using the restriction of invariant characters to the two centers. -/
theorem exists_shifts [IsAffineHom G.X.hom] {L : Type*} [Group L] [TopologicalSpace L]
    {P : TwistedSpace L X} (h : V.Lifts) (emb : F →+* K)
    (M : CentralMotion E P (Torus F J)) (p : X → Z) (hp : Continuous p)
    (sep : ∀ x y : E.ss, p x.val = p y.val ↔ Q.IsConjugate ⊤ (basePt x.val) (basePt y.val))
    (toral : ∀ x : E.ss, ∃ u, Q.IsConjugate ⊤ (basePt x.val) (Q.left (V.incl u) V.origin))
    (B' : ShiftCoordinates K J) (j' : B'.T.toGrp ⟶ V.U.toGrp)
    (m : J → I → ℤ) (compat : ∀ χ, B.coord (characterLattice.comapHom V.k (V.lattice χ)) =
      pullChar m (B'.coord (characterLattice.comapHom j' χ)))
    (geom : ∀ t, M.geom t = V.incl (rationalPoints.map j' (B'.point emb t)))
    (S : Finset (I → ℤ)) (roots_mem : ∀ χ ∈ roots (V.k ≫ V.j), B.coord χ ∈ S) :
    ∃ s : C → rationalPoints V.T.toGrp,
      (∀ x : E.ss, Q.IsConjugate ⊤ (basePt x.val) (V.chart.param (s (E.π x)))) ∧
      CentralTorusShifts emb (torusCentralizer (V.k ≫ V.j)) (fun c => V.chart.action (s c))
        (fun a => G.innerIso (rationalPoints.map (V.k ≫ V.j) (B.point emb a))) S
        (fun a => M.σ (torusMap m a)) := by
  obtain ⟨s, hs⟩ := V.representatives E p hp sep toral
  exact ⟨s, hs, V.chart.centralTorusShifts (V.generatorLifts h) emb M s hs B'
    (B.matrixMap B' m) j' (V.center_square B' j' m compat) m (B.matrixMap_pull B' m)
    geom S roots_mem⟩

end ClassQuotient
end Langlands.Endoscopy.Weighted
