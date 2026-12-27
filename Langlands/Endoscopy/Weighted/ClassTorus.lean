import Langlands.Endoscopy.Weighted.ShiftCoordinates
import Langlands.Endoscopy.Weighted.ClassMotion
import Langlands.Endoscopy.Weighted.MatchingFibresCount
import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit
import Langlands.GroupScheme.Rational.NormalRadicalConjugacy
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.SplitExistence.OppositeFactorPairs
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # Transport of geometric representatives along a central shift -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted
open OrbitalTranslation

universe u v
variable {K : Type v} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  {A : CommGroupScheme (Spec (CommRingCat.of K))} {θ : G ≅ G}
  {H Y : Type*} [Group H] {Q : TwistedSpace H Y}

/-- A torus in the ambient group with a fixed subtorus and a map to the
endoscopic torus. The kernel condition is the direction needed to lift an
equality of geometric parameters. -/
structure ClassTorus (A : CommGroupScheme (Spec (CommRingCat.of K))) (θ : G ≅ G)
    (Q : TwistedSpace H Y) where
  T : CommGroupScheme (Spec (CommRingCat.of K))
  U : CommGroupScheme (Spec (CommRingCat.of K))
  j : T.toGrp ⟶ G
  k : A.toGrp ⟶ T.toGrp
  τ : T.toGrp ≅ T.toGrp
  stable : j ≫ θ.hom = τ.hom ≫ j
  fixed : k ≫ τ.hom = k
  ξ : T.toGrp ⟶ U.toGrp
  kernel : ∀ x, rationalPoints.map ξ x = 1 → ∃ r, x = r / rationalPoints.map τ.hom r
  incl : rationalPoints U.toGrp →* H
  origin : Y
  generators : Set (MulAut (rationalPoints U.toGrp))
  orbit : ∀ x y, Q.IsConjugate ⊤ (Q.left (incl x) origin) (Q.left (incl y) origin) →
    ∃ w ∈ Submonoid.closure generators, w x = y

namespace ClassTorus
variable (D : ClassTorus A θ Q)

abbrev i : A.toGrp ⟶ G := D.k ≫ D.j

def param (t : rationalPoints D.T.toGrp) : Y :=
  Q.left (D.incl (rationalPoints.map D.ξ t)) D.origin

/-- Normalizer data on the generators of the target Weyl action. -/
def GeneratorLifts : Prop :=
  ∀ w ∈ D.generators, ∃ (v : D.T.toGrp ≅ D.T.toGrp) (n : rationalPoints G),
    D.i ≫ (G.innerIso n).hom = D.i ∧ rationalPoints.map θ.hom n = n ∧
    D.j ≫ (G.innerIso n).hom = v.hom ≫ D.j ∧
    ∀ t, rationalPoints.map D.ξ (rationalPoints.map v.hom t) = w (rationalPoints.map D.ξ t)

private theorem on_points {B C L : GroupScheme (Spec (CommRingCat.of K))}
    (f : B ⟶ C) (g : C ⟶ L) (x : rationalPoints B) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp [rationalPoints.map_apply]

theorem fixed_i : D.i ≫ θ.hom = D.i := by
  rw [i, Category.assoc, D.stable, ← Category.assoc, D.fixed]

theorem fixes_i (r : rationalPoints D.T.toGrp) :
    D.i ≫ (G.innerIso (rationalPoints.map D.j r)).hom = D.i := by
  rw [i, Category.assoc, rationalPoints.map_apply, ← innerIso_hom_comp,
    SplitExistence.innerIso_hom_eq_id_of_comm, Category.id_comp]

private theorem word (h : D.GeneratorLifts) (w : MulAut (rationalPoints D.U.toGrp))
    (hw : w ∈ Submonoid.closure D.generators) (x : rationalPoints D.T.toGrp) :
    ∃ (n : rationalPoints G) (t : rationalPoints D.T.toGrp),
      D.i ≫ (G.innerIso n).hom = D.i ∧ rationalPoints.map θ.hom n = n ∧
      n * rationalPoints.map D.j x = rationalPoints.map D.j t * n ∧
      rationalPoints.map D.ξ t = w (rationalPoints.map D.ξ x) := by
  induction hw using Submonoid.closure_induction generalizing x with
  | mem w hw =>
    obtain ⟨v, n, hi, hn, hv, hξ⟩ := h w hw
    refine ⟨n, rationalPoints.map v.hom x, hi, hn, ?_, hξ x⟩
    have e := congrArg (fun f => rationalPoints.map f x) hv
    rw [on_points, on_points, rationalPoints_map_innerIso] at e
    change n * rationalPoints.map D.j x * n⁻¹ = _ at e
    exact mul_inv_eq_iff_eq_mul.mp e
  | one => exact ⟨1, x, by rw [innerIso_one_hom, Category.comp_id], map_one _,
      by rw [one_mul, mul_one], rfl⟩
  | mul w v _ _ ihw ihv =>
    obtain ⟨m, t, hmi, hm, ht, hv⟩ := ihv x
    obtain ⟨n, s, hni, hn, hs, hw⟩ := ihw t
    refine ⟨n * m, s, ?_, by rw [map_mul, hm, hn], ?_, ?_⟩
    · rw [innerIso_mul_hom, ← Category.assoc, hmi, hni]
    · rw [mul_assoc, ht, ← mul_assoc, hs, mul_assoc]
    · rw [hw, hv]
      rfl

/-- A conjugator for torus representatives. The residual element in the
kernel of the quotient is removed by twisted conjugation inside the torus. -/
theorem conjugator (h : D.GeneratorLifts) (x y : rationalPoints D.T.toGrp)
    (hxy : Q.IsConjugate ⊤ (D.param x) (D.param y)) :
    ∃ g : rationalPoints G, D.i ≫ (G.innerIso g).hom = D.i ∧
      g * rationalPoints.map D.j x = rationalPoints.map D.j y * rationalPoints.map θ.hom g := by
  obtain ⟨w, hw, e⟩ := D.orbit _ _ hxy
  obtain ⟨n, t, hi, hn, ht, hξ⟩ := D.word h w hw x
  obtain ⟨r, hr⟩ := D.kernel (y / t) (by rw [map_div, hξ, e, div_self'])
  have hy : y * rationalPoints.map D.τ.hom r = r * t := div_eq_div_iff_mul_eq_mul.mp hr
  have hθ : rationalPoints.map θ.hom (rationalPoints.map D.j r) =
      rationalPoints.map D.j (rationalPoints.map D.τ.hom r) := by
    rw [← on_points, D.stable, on_points]
  refine ⟨rationalPoints.map D.j r * n, ?_, ?_⟩
  · rw [innerIso_mul_hom, ← Category.assoc, hi, D.fixes_i]
  · rw [map_mul, hn, hθ, mul_assoc, ht, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hy]

/-- The automorphism attached to the representative in the source torus. -/
def action (x : rationalPoints D.T.toGrp) : G ≅ G := adjointAt θ (rationalPoints.map D.j x)

theorem action_fixed (x : rationalPoints D.T.toGrp) : D.i ≫ (D.action x).hom = D.i := by
  rw [action, adjointAt, Iso.trans_hom, ← Category.assoc, D.fixed_i, D.fixes_i]

theorem action_mul (b : rationalPoints A.toGrp) (x : rationalPoints D.T.toGrp) :
    (D.action (rationalPoints.map D.k b * x)).hom =
      (D.action x).hom ≫ (G.innerIso (rationalPoints.map D.i b)).hom := by
  rw [action, action, adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom,
    map_mul, innerIso_mul_hom, Category.assoc, i, on_points]

theorem intertwine (h : D.GeneratorLifts) (x y : rationalPoints D.T.toGrp)
    (hxy : Q.IsConjugate ⊤ (D.param x) (D.param y)) :
    ∃ e : G ≅ G, (torusCentralizer D.i).comap e.hom = torusCentralizer D.i ∧
      (D.action x).hom ≫ e.hom = e.hom ≫ (D.action y).hom := by
  obtain ⟨g, hi, hg⟩ := D.conjugator h x y hxy
  refine ⟨G.innerIso g, ?_, ?_⟩
  · have e := torusCentralizer_eq_comap_of_iso D.i (G.innerIso g)
    rw [hi] at e
    exact e.symm
  · rw [action, action, adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom,
      Category.assoc, ← innerIso_mul_hom, hg, innerIso_mul_hom, ← Category.assoc,
      rationalPoints.map_apply θ.hom, ← innerIso_hom_comp, Category.assoc]

section Stable
variable {X L C R : Type*} [Group L] [TopologicalSpace L] [TopologicalSpace X]
  [TopologicalSpace C] [Group R] [TopologicalSpace R]
  {P : TwistedSpace L X} {basePt : X → Y} {E : StableProjection Q basePt C}

/-- The class of the translated representative is computed on the target.
Only the target class needs a point over the original field. -/
theorem translated (M : CentralMotion E P R) (s : C → rationalPoints D.T.toGrp)
    (hs : ∀ x : E.ss, Q.IsConjugate ⊤ (basePt x.val) (D.param (s (E.π x))))
    (b : rationalPoints A.toGrp) (t : R)
    (ht : M.geom t = D.incl (rationalPoints.map D.ξ (rationalPoints.map D.k b))) (c : C) :
    Q.IsConjugate ⊤ (D.param (s (M.σ t c))) (D.param (rationalPoints.map D.k b * s c)) := by
  obtain ⟨x, rfl⟩ := E.quotient.surjective c
  rw [M.σ_apply]
  apply MatchingFibresCount.isConjugate_trans Q
    (MatchingFibresCount.isConjugate_symm Q (hs (M.onPoints t x)))
  obtain ⟨g, hg, he⟩ := hs x
  refine ⟨g, hg, ?_⟩
  change Q.conj g (basePt (P.left (M.z t) x.val)) = _
  rw [M.extend, TwistedSpace.conj, ← Q.mul_left, Subgroup.mem_center_iff.mp (M.geomCentral t),
    Q.mul_left, Q.commute]
  change Q.left (M.geom t) (Q.conj g (basePt x.val)) = _
  rw [he, ht, param, param, map_mul, map_mul, Q.mul_left]

end Stable

section Coordinates
variable {F : Type u} [Field F] [TopologicalSpace F] {I J : Type} [Fintype I] [Fintype J]
  {X L C : Type*} [Group L] [TopologicalSpace L] [TopologicalSpace X] [TopologicalSpace C]
  {P : TwistedSpace L X} {basePt : X → Y} {E : StableProjection Q basePt C}
  {B : ShiftCoordinates K I} (V : ClassTorus B.T θ Q)

/-- The same character matrix gives the shift of semisimple classes and
the shift of their source representatives, up to a Levi-preserving isomorphism. -/
theorem shifted (h : V.GeneratorLifts) (emb : F →+* K)
    (M : CentralMotion E P (Torus F J)) (s : C → rationalPoints V.T.toGrp)
    (hs : ∀ x : E.ss, Q.IsConjugate ⊤ (basePt x.val) (V.param (s (E.π x))))
    (B' : ShiftCoordinates K J) (f : B.T.toGrp ⟶ B'.T.toGrp) (j' : B'.T.toGrp ⟶ V.U.toGrp)
    (square : V.k ≫ V.ξ = f ≫ j') (matrix : J → I → ℤ)
    (pull : ∀ χ, B.coord (characterLattice.comapHom f χ) = pullChar matrix (B'.coord χ))
    (geom : ∀ t, M.geom t = V.incl (rationalPoints.map j' (B'.point emb t)))
    (c : C) (a : Torus F I) :
    ∃ e : G ≅ G, (torusCentralizer V.i).comap e.hom = torusCentralizer V.i ∧
      (V.action (s (M.σ (torusMap matrix a) c))).hom ≫ e.hom =
        e.hom ≫ (V.action (s c)).hom ≫ (G.innerIso (rationalPoints.map V.i (B.point emb a))).hom := by
  rw [← V.action_mul]
  apply V.intertwine h
  apply V.translated M s hs
  rw [← on_points, square, on_points, B.map_point emb B' f matrix pull, geom]

open Langlands.GroupScheme.RelativeRoot in
/-- The geometric central-shift hypothesis from split torus coordinates,
the target class parametrization and lifts of its Weyl generators. -/
theorem centralTorusShifts [IsAffineHom G.X.hom] (h : V.GeneratorLifts) (emb : F →+* K)
    (M : CentralMotion E P (Torus F J)) (s : C → rationalPoints V.T.toGrp)
    (hs : ∀ x : E.ss, Q.IsConjugate ⊤ (basePt x.val) (V.param (s (E.π x))))
    (B' : ShiftCoordinates K J) (f : B.T.toGrp ⟶ B'.T.toGrp) (j' : B'.T.toGrp ⟶ V.U.toGrp)
    (square : V.k ≫ V.ξ = f ≫ j') (matrix : J → I → ℤ)
    (pull : ∀ χ, B.coord (characterLattice.comapHom f χ) = pullChar matrix (B'.coord χ))
    (geom : ∀ t, M.geom t = V.incl (rationalPoints.map j' (B'.point emb t)))
    (S : Finset (I → ℤ)) (roots_mem : ∀ χ ∈ roots V.i, B.coord χ ∈ S) :
    CentralTorusShifts emb (torusCentralizer V.i) (fun c => V.action (s c))
      (fun a => G.innerIso (rationalPoints.map V.i (B.point emb a))) S
      (fun a => M.σ (torusMap matrix a)) := by
  refine ⟨⟨B.T, V.i, B.coord, B.point emb, B.split, rfl, roots_mem,
    fun c => V.action_fixed (s c), fun _ => rfl, B.characterValue emb⟩, fun c => ?_⟩
  exact Eventually.of_forall (V.shifted h emb M s hs B' f j' square matrix pull geom c)

end Coordinates

end ClassTorus
end Langlands.Endoscopy.Weighted
