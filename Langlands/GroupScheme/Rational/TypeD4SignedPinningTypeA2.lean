import Langlands.GroupScheme.Rational.GaloisBorelFaceRoots
import Langlands.GroupScheme.Reductive.StandardLeviDerivedPinning
import Langlands.GroupScheme.Reductive.StarActionFiniteStageTorus
import Langlands.GroupScheme.Torus.SignedCharacterSplitting
import Langlands.LinearAlgebra.CartanD4StarFixedTypeA2

/-! # An actual quadratic-split A2 subgroup from a signed action on D4 -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

open Langlands.RootDatumNegation Langlands.LinearAlgebra
open MultiplicativeTypeAbsoluteEquivalence StarActionFiniteStage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

section SignedFace

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "E" => SeparableClosure F
local notation "bcE" => algebraBaseMap F E
local notation "BG" => GroupScheme.baseChange bcE
local notation "BC" => CommGroupScheme.baseChange bcE

private abbrev based (p : GaloisPinningData F E G) (σ : E ≃ₐ[F] E) :
    p.toSplitPinning.rootDatum.Aut := (p.starAction σ).val

private theorem zeroFaceGaloisCharacters (p : GaloisPinningData F E G)
    (ν : cocharacterLattice ((BC).obj p.torus))
    (hfix : ∀ (σ : E ≃ₐ[F] E) (j : p.rootIndex), p.rootDatum.root' j ν = 0 →
      (p.starAction σ).val.indexEquiv j = j)
    (hs : ∀ σ : E ≃ₐ[F] E, p.galoisAction σ = based p σ ∨
      p.galoisAction σ = negAut p.toSplitPinning.rootDatum * based p σ)
    (σ : E ≃ₐ[F] E) :
    (∀ j : p.rootIndex, p.rootDatum.root' j ν = 0 →
      characterLattice.galoisRepresentation F E p.torus σ (p.rootDatum.root j) = p.rootDatum.root j) ∨
    (∀ j : p.rootIndex, p.rootDatum.root' j ν = 0 →
      characterLattice.galoisRepresentation F E p.torus σ (p.rootDatum.root j) = -p.rootDatum.root j) := by
  let P := p.rootDatum
  have hχ (j : p.rootIndex) :
      characterLattice.galoisRepresentation F E p.torus σ (P.root j) =
        P.root ((p.galoisAction σ).indexEquiv j) :=
    (StarActionIndependence.galoisAction_weightMap_apply p σ (P.root j)).symm.trans
      ((p.galoisAction σ).root_weightMap_apply P P j)
  rcases hs σ with h | h
  · exact Or.inl fun j hj => by rw [hχ, h, hfix σ j hj]
  · right
    intro j hj
    rw [hχ, h]
    change P.root ((negAut P).indexEquiv ((p.starAction σ).val.indexEquiv j)) = -P.root j
    rw [hfix σ j hj, ← (negAut P).root_weightMap_apply P P]
    rfl

private theorem zeroFaceGaloisInvariant (p : GaloisPinningData F E G)
    (ν : cocharacterLattice ((BC).obj p.torus))
    (hchar : ∀ σ : E ≃ₐ[F] E,
      (∀ j : p.rootIndex, p.rootDatum.root' j ν = 0 →
        characterLattice.galoisRepresentation F E p.torus σ (p.rootDatum.root j) = p.rootDatum.root j) ∨
      (∀ j : p.rootIndex, p.rootDatum.root' j ν = 0 →
        characterLattice.galoisRepresentation F E p.torus σ (p.rootDatum.root j) = -p.rootDatum.root j)) :
    ∀ (σ : E ≃ₐ[F] E) (j : p.rootIndex),
      p.rootDatum.root' ((p.galoisAction σ).indexEquiv j) ν = 0 ↔
        p.rootDatum.root' j ν = 0 := by
  let P := p.rootDatum
  have h (σ : E ≃ₐ[F] E) (j : p.rootIndex) (hj : P.root' j ν = 0) :
      P.root' ((p.galoisAction σ).indexEquiv j) ν = 0 := by
    have hχ : P.root ((p.galoisAction σ).indexEquiv j) =
        characterLattice.galoisRepresentation F E p.torus σ (P.root j) :=
      ((p.galoisAction σ).root_weightMap_apply P P j).symm.trans
        (StarActionIndependence.galoisAction_weightMap_apply p σ (P.root j))
    change (P.toLinearMap.flip ν) (P.root ((p.galoisAction σ).indexEquiv j)) = 0
    rw [hχ]
    rcases hchar σ with hp | hn
    · rw [hp j hj]
      exact hj
    · rw [hn j hj, map_neg]
      exact neg_eq_zero.mpr hj
  intro σ j
  refine ⟨fun hj => ?_, h σ j⟩
  have hh := h σ⁻¹ ((p.galoisAction σ).indexEquiv j) hj
  rw [map_inv, RootPairing.Equiv.indexEquiv_inv] at hh
  change P.root' ((p.galoisAction σ).indexEquiv.symm ((p.galoisAction σ).indexEquiv j)) ν = 0 at hh
  rwa [Equiv.symm_apply_apply] at hh

private def firstTwoEquiv : {i : Fin 4 // i.val < 2} ≃ Fin 2 where
  toFun i := ⟨i.val.val, i.property⟩
  invFun i := ⟨Fin.castLE (by decide) i, i.isLt⟩
  left_inv i := Subtype.ext (Fin.ext rfl)
  right_inv i := Fin.ext rfl

private theorem characterSign_of_rootSign
    {D : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom D.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of E))}
    (hD : IsSemisimple D) (hT : IsSplitTorus T.toGrp)
    {i : T.toGrp ⟶ D} (hi : IsClosedSubgroup i)
    {J : Type u} {P : RootDatum J (characterLattice T) (cocharacterLattice T)}
    (hP : IsRootDatumOf i P) (f : characterLattice T →ₗ[ℤ] characterLattice T)
    (h : (∀ j, f (P.root j) = P.root j) ∨ (∀ j, f (P.root j) = -P.root j)) :
    (∀ χ, f χ = χ) ∨ (∀ χ, f χ = -χ) := by
  have he (g : characterLattice T →ₗ[ℤ] characterLattice T) (hg : ∀ j, g (P.root j) = P.root j)
      (χ : characterLattice T) : g χ = χ := by
    apply hD.character_eq_of_fixed_roots hT hi hP g ?_ χ
    intro α hα
    rw [← hP.2.1] at hα
    obtain ⟨j, rfl⟩ := hα
    exact hg j
  rcases h with h | h
  · exact Or.inl (he f h)
  · have hn (j : J) : (-f) (P.root j) = P.root j := by
      change -(f (P.root j)) = P.root j
      rw [h j, neg_neg]
    exact Or.inr fun χ => neg_eq_iff_eq_neg.mp (he (-f) hn χ)

/-- A signed absolute action on a numbered D4 pinning supplies a closed
simply connected A2 subgroup split over a quadratic Galois field. -/
theorem GaloisPinningData.exists_quadraticSplit_typeA2_of_typeD4_signed
    (p : GaloisPinningData F E G)
    (K₀ : Type u) [Field K₀] [Algebra F K₀] [FiniteDimensional F K₀] [IsGalois F K₀]
    (hK₀ : Module.finrank F K₀ = 2) (hsc : IsSimplyConnected G)
    (ht : IsMaximalTorus p.inclusion) (e : p.base.support ≃ Fin 4)
    (hD : ∀ i j, p.rootDatum.pairing (e.symm i).val (e.symm j).val = CartanMatrix.D 4 i j)
    (hs : ∀ σ : E ≃ₐ[F] E, p.galoisAction σ = based p σ ∨
      p.galoisAction σ = negAut p.toSplitPinning.rootDatum * based p σ) :
    ∃ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G) (hi : IsClosedSubgroup i),
      IsSimplyConnected D ∧
      ∃ (K : Type u) (_ : Field K) (_ : Algebra F K) (_ : FiniteDimensional F K) (_ : IsGalois F K),
        Module.finrank F K = 2 ∧
        letI := hi.isAffineHom
        ∃ (q : SplitPinning ((GroupScheme.baseChange (algebraBaseMap F K)).obj D))
          (f : q.base.support ≃ Fin 2),
          ∀ a b, q.rootDatum.pairing a.val b.val = CartanMatrix.A 2 (f a) (f b) := by
  classical
  obtain ⟨w, hA, hw⟩ := exists_reflection_fixed_pair_of_typeD4 p.rootDatum p.base e hD
  let B := p.base.map w
  let v : p.base.support ≃ B.support := p.base.supportMapEquiv w
  let e' : B.support ≃ Fin 4 := v.symm.trans e
  let p' : GaloisPinningData F E G :=
    { p with
      base := B
      pinning := RootPinning.ofSplitMaximalTorus p.isConnectedReductive p.isSplitTorus
        ((BG).map p.inclusion) p.isMaximalTorus p.rootDatum p.isRootDatum B }
  obtain ⟨m, hm, ν, hν⟩ := p.isSplitTorus.exists_scaled_pairings
    (fun a : B.support => p.rootDatum.root a.val)
    p'.toSplitPinning.linearIndependent_toRat_simpleRoot
    (fun a => if (e' a).val < 2 then 0 else 1)
  have hval (a : B.support) :
      p.rootDatum.root' a.val ν = if (e' a).val < 2 then 0 else m := by
    change p.rootDatum.toLinearMap (p.rootDatum.root a.val) ν = _
    rw [p.isRootDatum.1]
    by_cases h : (e' a).val < 2 <;> simpa [h] using hν a
  have hdom (a : B.support) : 0 ≤ p.rootDatum.root' a.val ν := by
    rw [hval]
    split <;> omega
  have hzero (a : B.support) : p.rootDatum.root' a.val ν = 0 ↔ (e' a).val < 2 := by
    rw [hval]
    by_cases h : (e' a).val < 2 <;> simp [h, hm.ne']
  have hstar (σ : E ≃ₐ[F] E) (j : p.rootIndex) (hj : p.rootDatum.root' j ν = 0) :
      (p.starAction σ).val.indexEquiv j = j := by
    apply indexEquiv_eq_of_root'_eq_zero p.rootDatum B ν (fun i hi => hdom ⟨i, hi⟩) _ ?_ hj
    intro i hi hz
    let a : B.support := ⟨i, hi⟩
    have ha : (e' a).val < 2 := (hzero a).mp hz
    have heq : (v (e.symm (e' a))).val = a.val := by simp [e']
    change w.indexEquiv (e.symm (e' a)).val = i at heq
    rw [← heq]
    exact hw (p.starAction σ).val (p.starAction σ).property (e' a) ha
  have hchar := zeroFaceGaloisCharacters p ν hstar hs
  obtain ⟨L⟩ := exists_galoisBorelFaceDerived_of_invariantCentralizer p' hsc ht ν
    (fun σ => p.galoisTransport_centralizer_of_stable_zeroRoots σ ν
      (zeroFaceGaloisInvariant p ν hchar σ))
  let D := L.derived
  let i : D ⟶ G := L.derivedInclusion ≫ L.inclusion
  have hi : IsClosedSubgroup i := L.isDerived.1.comp L.isClosed
  let : IsAffineHom D.X.hom := hi.isAffineHom
  let : LocallyOfFiniteType D.X.hom := hi.locallyOfFiniteType
  let : Smooth D.X.hom := L.isSimplyConnected.isSemisimple.isConnectedReductive.smooth
  let τ := (BC).map L.torusMap
  have hT := L.torus_maximal.1
  have hTE : IsTorus ((BC).obj L.torus).toGrp := IsTorus.baseChange_of_isAlgebraic F E _ hT
  have hSE : IsSplitTorus ((BC).obj L.torus).toGrp :=
    hTE.isSplitTorus_of_closed_in_split p.isSplitTorus τ (L.torusMap_closed.baseChange bcE)
  obtain ⟨R⟩ := L.nonempty_rootModel hSE hdom
  let e₂ := R.simpleEquiv.trans ((e'.subtypeEquiv hzero).trans firstTwoEquiv)
  have hpair (a c : R.face.base.support) :
      R.rootDatum.pairing a.val c.val = CartanMatrix.A 2 (e₂ a) (e₂ c) := by
    have heq (a : R.face.base.support) :
        w.indexEquiv (e.symm (Fin.castLE (by decide) (e₂ a))).val = (R.face.indexEquiv a.val).val := by
      let x := (R.simpleEquiv a).val
      have hx : Fin.castLE (by decide) (e₂ a) = e' x := Fin.ext rfl
      rw [hx]
      change (v (e.symm (e' x))).val = x.val
      have he : e.symm (e' x) = v.symm x := e.symm_apply_apply _
      rw [he, v.apply_symm_apply]
    rw [R.face.pairing_eq, ← heq a, ← heq c]
    exact hA _ _
  obtain ⟨rEquiv, hRestrict⟩ := L.exists_rootEquiv hSE R.isRootDatum
  have hroot (j : R.rootIndex) :
      R.rootDatum.root j = τ ≫ p.rootDatum.root (rEquiv j).val := (hRestrict j).1
  have hsign (σ : E ≃ₐ[F] E) :
      (∀ χ, characterLattice.galoisRepresentation F E L.torus σ χ = χ) ∨
        (∀ χ, characterLattice.galoisRepresentation F E L.torus σ χ = -χ) := by
    let r := characterLattice.galoisRepresentation F E L.torus σ
    have hsem : IsSemisimple ((BG).obj D) := isSemisimpleFieldExtension F E D L.isSimplyConnected.isSemisimple
    have htE := (maximalTorusBaseChange F E D L.torus L.torusInclusion
      hT L.torus_maximal.2.1).mp L.torus_maximal
    have hroots (j : R.rootIndex) :
        r (R.rootDatum.root j) =
          τ ≫ characterLattice.galoisRepresentation F E p.torus σ
            (p.rootDatum.root (rEquiv j).val) := by
      rw [hroot]
      exact characterLattice.galoisRepresentation_naturality F E L.torusMap σ _
    apply characterSign_of_rootSign hsem hSE htE.2.1 R.isRootDatum r
    rcases hchar σ with hp | hn
    · exact Or.inl fun j =>
        (hroots j).trans ((congrArg (τ ≫ ·) (hp _ (rEquiv j).property)).trans (hroot j).symm)
    · refine Or.inr fun j => (hroots j).trans ((congrArg (τ ≫ ·) (hn _ (rEquiv j).property)).trans ?_)
      exact (Preadditive.comp_neg _ _).trans (congrArg Neg.neg (hroot j).symm)
  refine ⟨D, i, hi, L.isSimplyConnected, ?_⟩
  have hpin (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
      (hK : Module.finrank F K = 2)
      (hSK : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj L.torus).toGrp) :
      ∃ (K : Type u) (_ : Field K) (_ : Algebra F K) (_ : FiniteDimensional F K) (_ : IsGalois F K),
        Module.finrank F K = 2 ∧
        ∃ (q : SplitPinning ((GroupScheme.baseChange (algebraBaseMap F K)).obj D))
          (f : q.base.support ≃ Fin 2),
          ∀ a b, q.rootDatum.pairing a.val b.val = CartanMatrix.A 2 (f a) (f b) := by
    let φ : K →ₐ[F] E := IsSepClosed.lift
    let : Algebra K E := φ.toRingHom.toAlgebra
    let : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
    obtain ⟨r, _, f, _, _, hb, _⟩ :=
      exists_stage_torus R.pinning (algebraBaseMap_tower K E) hSK
    let z := f.indexEquiv.subtypeEquiv hb
    exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hK, r.toSplitPinning,
      z.trans e₂, fun a c => f.toHom.pairing.symm.trans (hpair (z a) (z c))⟩
  rcases hT.isSplit_or_exists_quadratic_of_signed_characters hsign with hS | ⟨K, _, _, _, _, hK, hSK⟩
  · exact hpin K₀ hK₀ (hS.baseChange (algebraBaseMap F K₀))
  · exact hpin K hK hSK

end SignedFace

end Langlands.GroupScheme
