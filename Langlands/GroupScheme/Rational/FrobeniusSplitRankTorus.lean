import Langlands.GroupScheme.Rational.FrobeniusSplitRankPoints
import Langlands.GroupScheme.Rational.CharacterGaloisAction
import Langlands.GroupScheme.Rational.CharacterLine
import Langlands.GroupScheme.Rational.RootFixedTorusSplitting
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Torus.RationalCharacterSeparation
import Langlands.GroupScheme.Reductive.StarActionFiniteStageTower
import Langlands.GroupScheme.Rational.GeometricRadicalTorusQuotient
import Langlands.GroupScheme.Absolute.SolvableTorusQuotientProof
import Langlands.GroupScheme.Reductive.SeparableUnipotentRadicalProof
import Langlands.GroupScheme.Torus.UnipotentQuotientMaximalSplit

/-! # Splitting the torus quotient by Frobenius on a dense subgroup -/

noncomputable section

universe u r
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.FrobeniusSplitRank
open GaloisPointComparison StarActionFiniteStage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000
set_option maxRecDepth 6500

/-- Rational characters on a reduced group are determined by their values
on an abstract subgroup with Zariski dense image. -/
theorem character_ext {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsReduced G.X.left] (H : Subgroup (rationalPoints G)) (hd : Dense (rationalPointImage G H))
    {χ ψ : rationalCharacters G}
    (he : ∀ x : H, rationalCharacterEval χ x.val = rationalCharacterEval ψ x.val) :
    χ = ψ := by
  have hd' : Dense (⋃ x : H, Set.range x.val.left) := by
    apply hd.mono
    rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, _, rfl⟩
  have hl : χ.toMul.hom.hom.left = ψ.toMul.hom.hom.left := by
    apply RationalCharacterSeparation.ext_of_dense_iUnion_range
      (GroupScheme.Gm (Spec (CommRingCat.of K))).X.hom
      ((Over.w χ.toMul.hom.hom).trans (Over.w ψ.toMul.hom.hom).symm)
      (fun x : H => x.val.left) hd'
    intro x
    have hx : x.val ≫ χ.toMul.hom.hom = x.val ≫ ψ.toMul.hom.hom :=
      (Gm.affinePointsEquiv _).injective (he x)
    exact congrArg (fun q => q.left) hx
  apply congrArg Additive.ofMul
  apply Grp.hom_ext
  exact Over.OverMorphism.ext hl

variable {k K : Type u} [Field k] [Fintype k] [Field K] [Algebra k K] [IsAlgClosure k K]

local notation "B" => GroupScheme.baseChange (algebraBaseMap k K)
local notation "φ" => FiniteField.frobeniusAlgEquivOfAlgebraic k K

/-- If Frobenius fixes every geometric character of a torus, the torus splits.
Compare with a finite splitting field, where Frobenius generates the Galois group. -/
theorem split_of_fixed {Q : GroupScheme (Spec (CommRingCat.of k))} (hQ : IsTorus Q)
    (hfix : ∀ χ : rationalCharacters (baseChanged k K Q),
      rationalCharacters.galoisRepresentation k K Q φ χ = χ) : IsSplitTorus Q := by
  let T : CommGroupScheme (Spec (CommRingCat.of k)) := { Q with comm := hQ.isCommMonObj }
  have hT (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)) :
      characterLattice.galoisRepresentation k K T φ χ = χ := by
    obtain ⟨ψ, rfl⟩ := (rationalCharacters.equivCharacterLattice _).surjective χ
    rw [← rationalCharacters.equivCharacterLattice_galoisRepresentation]
    exact congrArg _ (hfix ψ)
  obtain ⟨L, _, _, _, _, hL⟩ := torusFiniteGaloisSplitting k T.toGrp hQ
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  let τ : L →ₐ[k] K := IsAlgClosed.lift
  let : Algebra L K := τ.toRingHom.toAlgebra
  let : IsScalarTower k L K := IsScalarTower.of_algebraMap_eq' τ.comp_algebraMap.symm
  have : Finite L := Module.finite_of_finite k
  let a := algebraBaseMap k L
  let j := algebraBaseMap L K
  let b := algebraBaseMap k K
  have hc : j ≫ a = b := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact congrArg CommRingCat.ofHom (IsScalarTower.algebraMap_eq k L K).symm
  let TL := (CommGroupScheme.baseChange a).obj T
  let e := towerIsoOf a j T b hc
  let f := (characterLattice.congr e).symm.toAddMonoidHom.comp
    (characterLattice.baseChange j TL)
  have hf : Function.Injective f := (characterLattice.congr e).symm.injective.comp
    (hL.characterLattice_baseChange_bijective j TL).injective
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k L
  have hcomm : j ≫ galoisBaseMap k L σ = galoisBaseMap k K φ ≫ j := by
    change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _) =
      Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _)
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact map_pow (algebraMap L K) x (Fintype.card k)
  let ρ := characterLattice.galoisRepresentation k L T
  have hσ (χ : characterLattice TL) : ρ σ χ = χ := by
    apply hf
    exact (towerCharacterOf_transport a j T b hc (galoisBaseMap k L σ) (galoisBaseMap_over k L σ)
      (galoisBaseMap k K φ) (galoisBaseMap_over k K φ) hcomm χ).trans (hT _)
  apply IsSplitTorus.of_galoisFixedCharacters (T := T) (L := L) hL
  intro g χ
  obtain ⟨n, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k L).surjective g
  change ρ (σ ^ n.val) χ = χ
  have hp (m : ℕ) : ρ (σ ^ m) χ = χ := by
    induction m with
    | zero => rw [pow_zero, map_one]; rfl
    | succ m ih => rw [pow_succ, map_mul, Module.End.mul_apply, hσ, ih]
  exact hp _

variable {D : GroupScheme (Spec (CommRingCat.of k))} [Smooth D.X.hom]
    {I : Type r} {Ω : Type r} [Field Ω]

private theorem eval_fixed {X : Type*} [Group X] {H : Subgroup X}
    (π : H →* (I → Ωˣ))
    (hker : ∀ x : H, π x = 1 → ∃ m : ℕ, x ^ (ringChar k ^ m) = 1)
    (f : X →* Kˣ) (x y : H) (h : π y = π x ^ Nat.card k) (a : Kˣ)
    (ha : f y.val = Units.map (φ).toMonoidHom a) : f x.val = a := by
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have : CharP K (ringChar k) := charP_of_injective_ringHom (algebraMap k K).injective _
  obtain ⟨m, hm⟩ := hker (y / x ^ Nat.card k) (by rw [map_div, map_pow, h, div_self'])
  let g := f.comp H.subtype
  have ht : g (y / x ^ Nat.card k) = 1 := by
    apply unit_eq_one (p := ringChar k) (m := m)
    rw [← map_pow, hm, map_one]
  rw [map_div, map_pow, div_eq_one] at ht
  change f y.val = f x.val ^ Nat.card k at ht
  rw [ha, Nat.card_eq_fintype_card] at ht
  apply Units.ext
  apply (φ).injective
  exact congrArg (fun z : Kˣ => (z : K)) ht.symm

private theorem character_eq {E : GroupScheme (Spec (CommRingCat.of K))} [IsReduced E.X.left]
    (H : Subgroup (rationalPoints E)) (hd : Dense (rationalPointImage E H))
    (π : H →* (I → Ωˣ))
    (hker : ∀ x : H, π x = 1 → ∃ m : ℕ, x ^ (ringChar k ^ m) = 1)
    (F : MulAut (rationalPoints E))
    (hF : ∀ x : H, ∃ y : H, y.val = F x.val ∧ π y = π x ^ Nat.card k)
    (ψ χ : rationalCharacters E)
    (he : ∀ x : rationalPoints E,
      rationalCharacterEval ψ (F x) = Units.map (φ).toMonoidHom (rationalCharacterEval χ x)) :
    ψ = χ := by
  apply character_ext H hd
  intro x
  obtain ⟨y, hy, hy'⟩ := hF x
  exact eval_fixed (k := k) π hker (rationalCharacterEval ψ) x y hy'
    (rationalCharacterEval χ x.val)
    ((congrArg (rationalCharacterEval ψ) hy).trans (he x.val))

omit [Fintype k] [IsAlgClosure k K] in
private theorem base_reduced : IsReduced (baseChanged k K D).X.left := by
  have : Smooth (baseChanged k K D).X.hom :=
    inferInstanceAs (Smooth (pullback.snd D.X.hom (baseMap k K)))
  exact Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      (baseChanged k K D).X.hom

/-- The comparison with the q-power map makes all the geometric characters
of the group fixed by arithmetic Frobenius. -/
private theorem eq_of_eval (H : Subgroup (rationalPoints ((B).obj D)))
    (hd : Dense (rationalPointImage ((B).obj D) H)) (π : H →* (I → Ωˣ))
    (hker : ∀ x : H, π x = 1 → ∃ m : ℕ, x ^ (ringChar k ^ m) = 1)
    (hφ : ∀ x : H, ∃ y : H, y.val = rationalConjugate k K D φ x.val ∧
      π y = π x ^ Nat.card k) (χ ψ : rationalCharacters ((B).obj D))
    (he : ∀ x : rationalPoints (baseChanged k K D),
      rationalCharacterEval ψ (rationalConjugate k K D φ x) =
      Units.map (φ).toMonoidHom (rationalCharacterEval χ x)) :
    ψ = χ := by
  have : IsReduced ((B).obj D).X.left := base_reduced
  exact character_eq (E := (B).obj D) H hd π hker (rationalConjugate k K D φ) hφ
    ψ χ he

omit [Smooth D.X.hom] in
private theorem spec_eval (χ : rationalCharacters ((B).obj D)) :
    ∀ x : rationalPoints (baseChanged k K D),
      rationalCharacterEval (rationalCharacters.galoisRepresentation k K D φ χ)
        (rationalConjugate k K D φ x) =
      Units.map (φ).toMonoidHom (rationalCharacterEval χ x) :=
  rationalCharacterEval_galoisRepresentation k K D φ χ

theorem characters_fixed (H : Subgroup (rationalPoints ((B).obj D)))
    (hd : Dense (rationalPointImage ((B).obj D) H)) (π : H →* (I → Ωˣ))
    (hker : ∀ x : H, π x = 1 → ∃ m : ℕ, x ^ (ringChar k ^ m) = 1)
    (hφ : ∀ x : H, ∃ y : H, y.val = rationalConjugate k K D φ x.val ∧
      π y = π x ^ Nat.card k) (χ : rationalCharacters ((B).obj D)) :
    rationalCharacters.galoisRepresentation k K D φ χ = χ :=
  eq_of_eval H hd π hker hφ χ _ (spec_eval χ)

omit [Smooth D.X.hom] in
private theorem quotient_split {U Q : GroupScheme (Spec (CommRingCat.of k))}
    {i : U ⟶ D} {q : D ⟶ Q} (hQ : IsTorus Q)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range ((B).map i)) ((B).map q))
    (hfix : ∀ χ : rationalCharacters ((B).obj D),
      rationalCharacters.galoisRepresentation k K D φ χ = χ) : IsSplitTorus Q := by
  apply split_of_fixed (K := K) hQ
  intro χ
  have : Flat ((B).map q).hom.hom.left := hq.1
  have : Surjective ((B).map q).hom.hom.left := hq.2.1
  have : Epi ((B).map q).hom.hom.left := Flat.epi_of_flat_of_surjective _
  apply characterRestrict_injective_of_scheme_epi ((B).map q)
  exact (rationalCharacters.characterRestrict_galoisRepresentation k K q φ χ).trans (hfix _)

private theorem quotient_kernel {L : Type u} [Field L] [PerfectField L]
    {p : ℕ} [Fact p.Prime] [CharP L p]
    {E U Q : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom E.X.hom]
    {i : U ⟶ E} {q : E ⟶ Q} (hi : IsUnipotentRadical i)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q)
    (x : rationalPoints E) (hx : rationalPoints.map q x = 1) :
    ∃ m : ℕ, x ^ (p ^ m) = 1 := by
  have : IsAffineHom U.X.hom := hi.isClosedSubgroup.isAffineHom
  have : Smooth U.X.hom := hi.smooth
  have hmem : x ∈ (SubgroupFunctor.range i).carrier (Over.mk (𝟙 _)) := by
    rw [← hq.2.2.2, mem_range_kernelι_iff]
    exact hx
  obtain ⟨u, hu⟩ := SubgroupFunctor.mem_range.mp hmem
  obtain ⟨m, hm⟩ := hi.isUnipotent.exists_pow_prime_pow_eq_one (p := p) u
  change rationalPoints.map i u = x at hu
  exact ⟨m, by rw [← hu, ← map_pow, hm, map_one]⟩

private theorem rank_of_projection {L : Type u} [Field L] [IsAlgClosed L]
    [IsAlgClosed Ω] [Finite I] {p : ℕ} [Fact p.Prime] [CharP L p] [CharP Ω p]
    {X Y : Type u} [Group X] [Group Y] (H : Subgroup X) (π : H →* (I → Ωˣ))
    (hs : Function.Surjective π) (hker : ∀ x : H, π x = 1 → ∃ m : ℕ, x ^ (p ^ m) = 1)
    (g : X →* Y) (hg : ∀ x, g x = 1 → ∃ m : ℕ, x ^ (p ^ m) = 1)
    {J : Type u} [Finite J] (a : Y ≃* (J → Lˣ)) : Nat.card I ≤ Nat.card J := by
  let f := a.toMonoidHom.comp (g.comp H.subtype)
  apply card_le p π f hs
  intro x
  refine ⟨fun hx => kill f (hker x hx), fun hx => ?_⟩
  have hz : g x.val = 1 := a.injective (hx.trans (map_one a).symm)
  obtain ⟨m, hm⟩ := hg x.val hz
  exact kill π (p := p) ⟨m, Subtype.ext hm⟩

variable [IsAffineHom D.X.hom] [ConnectedSpace D.X.left]

/-- The rank comparison for a dense subgroup of a connected group. -/
theorem dense_rank [IsAlgClosed Ω] [Finite I] (hchar : ringChar Ω = ringChar k)
    (H : Subgroup (rationalPoints (baseChanged k K D)))
    (hd : Dense (rationalPointImage (baseChanged k K D) H)) (π : H →* (I → Ωˣ))
    (hs : Function.Surjective π)
    (hker : ∀ x : H, π x = 1 → ∃ m : ℕ, x ^ (ringChar k ^ m) = 1)
    (hφ : ∀ x : H, ∃ y : H, y.val = rationalConjugate k K D φ x.val ∧
      π y = π x ^ Nat.card k) (hsol : IsSolvableGroupScheme D) :
    (Nat.card I : ℕ∞) ≤ splitRank D := by
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have : CharP K (ringChar k) := charP_of_injective_ringHom (algebraMap k K).injective _
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  have : CharP Ω (ringChar k) := hchar ▸ ringChar.charP Ω
  obtain ⟨U, i, hi⟩ := unipotentRadicalExistence k D
  have hgeom : LeviSubgroup.IsGeometricUnipotentRadical i :=
    ⟨hi, SeparableUnipotentRadical.isUnipotentRadical_baseChange (K := AlgebraicClosure k) hi⟩
  let A := hgeom.torusQuotient solvableTorusQuotient hsol
  let Q := A.quotient
  let q := A.projection
  have hQ : IsTorus Q := A.isTorus
  have hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q := A.isFppfQuotient
  have hqK : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range ((B).map i)) ((B).map q) := by
    rw [SubgroupFunctor.range_baseChangeHom]
    exact hq.baseChange (algebraBaseMap k K)
  have hsplit : IsSplitTorus Q := quotient_split (K := K) (i := i) (q := q) hQ hqK
    (characters_fixed H hd π hker hφ)
  have : IsAffineHom Q.X.hom := hsplit.isAffineHom
  have : Smooth Q.X.hom := A.smooth
  obtain ⟨J, _, ⟨e⟩⟩ := hsplit
  let a : rationalPoints (baseChanged k K Q) ≃* (J → Kˣ) :=
    (baseChangeCoeffEquiv k K Q).trans ((isoPointsEquiv e (Over.mk (baseMap k K))).trans
      (splitTorus.affinePointsEquiv J (baseMap k K)))
  have hU : IsUnipotentRadical ((B).map i) :=
    SeparableUnipotentRadical.isUnipotentRadical_baseChange (K := K) hi
  have : IsAffineHom ((B).obj D).X.hom := by
    change IsAffineHom (pullback.snd D.X.hom (algebraBaseMap k K))
    infer_instance
  have hle := rank_of_projection H π hs hker (rationalPoints.map ((B).map q))
    (quotient_kernel (p := ringChar k) hU hqK) a
  have : Smooth U.X.hom := hi.smooth
  have : ConnectedSpace U.X.left := hi.connectedSpace
  rw [splitRank_eq_of_perfect_field_unipotent_quotient i hi.isClosedSubgroup hi.isUnipotent q hq]
  exact (Nat.cast_le.mpr hle).trans
    (card_le_splitRank J e.inv (IsClosedSubgroup.of_iso e.symm))

end Langlands.GroupScheme.FrobeniusSplitRank
