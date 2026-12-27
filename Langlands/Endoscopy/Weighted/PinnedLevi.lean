import Langlands.Endoscopy.Weighted.PinningClasses
import Langlands.Endoscopy.TransferFactor.CanonicalTitsProductProof
import Langlands.Endoscopy.TransferFactor.TitsWordComparisonProof
import Langlands.Endoscopy.TwistedTransferFactor.TitsAction

/-! # Fixed normalizer representatives in a pinned Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.PinningClasses
open OrbitalTranslation TransferFactor TwistedTransferFactor

universe u v
variable {K : Type v} [Field K] {H L G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] {Y : Type*} {Q : TwistedSpace (rationalPoints H) Y}
  {A : CommGroupScheme (Spec (CommRingCat.of K))} {θ : G ≅ G} {D : PinningClasses H Q}

/-- Source pinning for the twisted Levi mapping to the ambient group. The
comparison with the target is imposed only on the character lattices. -/
structure PinnedLevi (D : PinningClasses H Q) (L : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom L.X.hom] (A : CommGroupScheme (Spec (CommRingCat.of K))) (θ : G ≅ G) where
  p : SplitPinning L
  i : L ⟶ G
  twist : L ≅ L
  equivariant : i ≫ θ.hom = twist.hom ≫ i
  act : TitsAction p (rationalPoints.map twist.hom)
  τ : p.torus ≅ p.torus
  stable : p.inclusion ≫ twist.hom = CommGroupScheme.groupHom τ.hom ≫ p.inclusion
  k : A.toGrp ⟶ p.torus.toGrp
  fixed : k ≫ CommGroupScheme.groupHom τ.hom = k
  central : ∀ a : p.base.support, characterLattice.comapHom k (p.rootDatum.root a) = 0
  lattice : characterLattice D.pin.torus →+ characterLattice p.torus
  invariants : InvariantLatticeMap τ lattice

namespace PinnedLevi
variable (V : D.PinnedLevi L A θ)

/-- Each target reflection is induced by a fixed element of the source Weyl group. -/
def Comparison : Prop :=
  ∀ α : D.pin.rootIndex, ∃ w : V.p.rootDatum.weylGroup, V.act.weyl w = w ∧
    ∀ χ, w.val.weightEquiv (V.lattice χ) = V.lattice (D.pin.rootDatum.reflection α χ)

def source : D.Source A θ where
  T := V.p.torus
  split := V.p.isSplitTorus
  j := V.p.inclusion ≫ V.i
  k := V.k
  τ := V.τ
  stable := by rw [Category.assoc, V.equivariant, ← Category.assoc, V.stable, Category.assoc]
  fixed := V.fixed
  lattice := V.lattice
  invariants := V.invariants

private local instance (p : SplitPinning L) : Mono p.inclusion.hom.hom.left :=
  p.isMaximalTorus.2.1.mono

private theorem restrict_word (l : List V.p.base.support) (χ : characterLattice V.p.torus) :
    characterLattice.comapHom V.k
      (weylAction V.p.inclusion (l.map V.p.titsNormalizerPoint).prod χ) =
      characterLattice.comapHom V.k χ := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, map_one]; rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, LinearEquiv.mul_apply,
      V.p.weylAction_titsNormalizerPoint, RootPairing.reflection_apply, map_sub,
      map_zsmul, V.central a, smul_zero, sub_zero, ih]

private theorem fixed_word (l : List V.p.base.support) :
    rationalPoints.map V.twist.hom (l.map V.p.titsNormalizerPoint).prod.val =
      ((l.map V.act.simple).map V.p.titsNormalizerPoint).prod.val := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, Subgroup.coe_one, map_one]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, map_mul, V.act.lift, ih]

/-- A fixed Weyl element has a fixed representative whose inverse acts on
characters by that Weyl element and fixes the central embedding. -/
theorem representative (w : V.p.rootDatum.weylGroup) (hw : V.act.weyl w = w) :
    ∃ n : normalizerPoints V.p.inclusion,
      rationalPoints.map V.twist.hom n.val = n.val ∧
      weylAction V.p.inclusion n = w.val.weightEquiv ∧
      V.k ≫ CommGroupScheme.groupHom (normalizingAut V.p.inclusion n).inv = V.k := by
  obtain ⟨N, hN⟩ := canonicalTitsProduct K L V.p
  obtain ⟨l, hl, hmin⟩ := hN.1 w
  have hn : N w = (l.map V.p.titsNormalizerPoint).prod := by
    rw [← hl]; exact hN.2.1 l (by rw [hl]; exact hmin)
  refine ⟨N w, ?_, titsWordComparison.1 K L V.p N hN w, ?_⟩
  · have hperm : ((l.map V.act.simple).map (simpleReflection V.p)).prod = w := by
      conv_rhs => rw [← hw, ← hl, map_list_prod]
      simp only [List.map_map, Function.comp_def, V.act.reflection]
    have hn' : N w = ((l.map V.act.simple).map V.p.titsNormalizerPoint).prod := by
      rw [← hperm]
      apply hN.2.1
      rw [List.length_map, hperm]
      exact hmin
    conv_lhs => rw [hn, V.fixed_word]
    exact congrArg Subtype.val hn'.symm
  · rw [hn]
    have e : (Additive.ofMul V.k : A ⟶ V.p.torus) ≫
        (normalizingAut V.p.inclusion (l.map V.p.titsNormalizerPoint).prod).inv =
        Additive.ofMul V.k := by
      apply V.p.isSplitTorus.hom_ext_of_characters
      intro χ
      exact (Category.assoc (Additive.ofMul V.k : A ⟶ V.p.torus)
        (normalizingAut V.p.inclusion (l.map V.p.titsNormalizerPoint).prod).inv χ).trans
          (V.restrict_word l χ)
    exact congrArg Additive.toMul e

variable [IsAlgClosed K]

/-- Lift a reflection in the target to an ambient normalizer point by
mapping the inverse Tits representative through the Levi. -/
theorem lifts (h : V.Comparison) : V.source.quotient.Lifts := by
  rintro _ ⟨α, σ, hσ, rfl⟩
  obtain ⟨w, hw, hχ⟩ := h α
  obtain ⟨n, hf, he, hk⟩ := V.representative w hw
  let e := normalizingAut V.p.inclusion n
  let m := rationalPoints.map V.i n.val⁻¹
  have heq : (V.p.inclusion ≫ V.i) ≫ (G.innerIso m).hom =
      CommGroupScheme.groupHom e.inv ≫ (V.p.inclusion ≫ V.i) := by
    have ha := (isNormalizingPoint_normalizingAut V.p.inclusion n).inv
    change V.p.inclusion ≫ (L.innerIso n.val⁻¹).hom =
      CommGroupScheme.groupHom e.inv ≫ V.p.inclusion at ha
    rw [Category.assoc, show m = n.val⁻¹ ≫ V.i.hom.hom from rfl,
      ← innerIso_hom_comp, ← Category.assoc, ha, Category.assoc]
  refine ⟨CommGroupScheme.toGrpIso e.symm, m, ?_, ?_, heq, ?_⟩
  · change (V.k ≫ V.p.inclusion ≫ V.i) ≫ (G.innerIso m).hom = V.k ≫ V.p.inclusion ≫ V.i
    rw [Category.assoc, heq, ← Category.assoc, hk]
  · change rationalPoints.map (V.i ≫ θ.hom) n.val⁻¹ = m
    rw [V.equivariant]
    change rationalPoints.map V.i (rationalPoints.map V.twist.hom n.val⁻¹) = m
    rw [map_inv, hf]
  · intro χ
    change weylAction V.p.inclusion n (V.lattice χ) = V.lattice (characterAut σ χ)
    rw [he, hσ]
    exact hχ χ

variable {I J : Type} [Fintype I] [Fintype J] {B : ShiftCoordinates K I}
  {F : Type u} [Field F] [TopologicalSpace F] {X C : Type*} [TopologicalSpace X]
  [TopologicalSpace C] {b : X → Y} (E : StableProjection Q b C)
  (W : D.PinnedLevi L B.T θ)

theorem exists_shifts [IsAffineHom G.X.hom] [TopologicalSpace K] [T2Space K]
    {R : Type*} [Group R] [TopologicalSpace R] {P : TwistedSpace R X}
    (h : W.Comparison) (emb : F →+* K) (M : CentralMotion E P (Torus F J))
    (ss : ∀ x : E.ss, D.Semisimple (b x.val))
    (cont : ∀ f : Γ(H.X.left, ⊤), Continuous fun x =>
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom ((D.coord (b x)).left.appTop.hom f))
    (B' : ShiftCoordinates K J) (j' : B'.T.toGrp ⟶ D.pin.torus.toGrp)
    (m : J → I → ℤ) (compat : ∀ χ, B.coord (characterLattice.comapHom W.k (W.lattice χ)) =
      pullChar m (B'.coord (characterLattice.comapHom j' χ)))
    (geom : ∀ t, M.geom t = rationalPoints.map D.pin.inclusion
      (rationalPoints.map j' (B'.point emb t)))
    (S : Finset (I → ℤ)) (roots_mem : ∀ χ ∈ roots (W.k ≫ W.p.inclusion ≫ W.i), B.coord χ ∈ S) :
    ∃ s : C → rationalPoints W.p.torus.toGrp,
      (∀ x : E.ss, Q.IsConjugate ⊤ (b x.val) (W.source.quotient.chart.param (s (E.π x)))) ∧
      CentralTorusShifts emb (torusCentralizer (W.k ≫ W.p.inclusion ≫ W.i))
        (fun c => W.source.quotient.chart.action (s c))
        (fun a => G.innerIso (rationalPoints.map (W.k ≫ W.p.inclusion ≫ W.i) (B.point emb a))) S
        (fun a => M.σ (torusMap m a)) :=
  W.source.quotient.exists_shifts E (W.lifts h) emb M (fun x => D.values (b x))
    (D.continuous_values b cont) (fun x y => D.values_eq (ss x) (ss y))
    (fun x => D.toral (ss x)) B' j' m compat geom S roots_mem

end PinnedLevi
end Langlands.Endoscopy.Weighted.PinningClasses
