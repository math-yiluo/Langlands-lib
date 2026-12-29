import Langlands.Endoscopy.Weighted.TorsionCoordinatesConjugator
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Langlands.GroupScheme.Torus.CocharacterDatum
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.CyclicCenterKernelModel
import Langlands.FieldTheory.AbsoluteGaloisOrbitField
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Rational.TorusCentralizer
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterProof
import Langlands.GroupScheme.Reductive.StarAction
import Mathlib.Algebra.Category.Grp.Injective

/-! # Orbit coordinates on the geometric points of a torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Weighted.Unramified.TorsionCoordinatesAxis

open GroupScheme GaloisPointComparison GaloisPoint

variable {F : Type} [Field F]

local notation "Ω" => SeparableClosure F
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F
local notation "A" => CommAlgCat.of F (SeparableClosure F)
local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

section Value

variable (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Evaluation of a geometric character at a geometric point. -/
def value (χ : characterLattice ((BC).obj T)) : affinePoints T.toGrp A →* Ωˣ :=
  (show Lie.AffinePoints ((BC).obj T).toGrp Ω →* Ωˣ from
    { toFun := Lie.characterValue χ
      map_one' := CocharacterDatum.characterValue_one χ
      map_mul' := CocharacterDatum.characterValue_mul χ }).comp
    (Lie.affineBaseChangeEquiv F Ω T.toGrp Ω).symm.toMonoidHom

/-- The value of a character is the character value of the corresponding point of the base
change. -/
theorem value_apply (χ : characterLattice ((BC).obj T)) (x : affinePoints T.toGrp A) :
    value T χ x = Lie.characterValue χ ((Lie.affineBaseChangeEquiv F Ω T.toGrp Ω).symm x) := rfl

/-- Character values are Galois equivariant: `(σχ)(σx) = σ(χ(x))`. -/
theorem value_action (σ : Γ) (χ : characterLattice ((BC).obj T)) (x : affinePoints T.toGrp A) :
    (value T (characterLattice.galoisRepresentation F Ω T σ χ) (σ • x) : Ω) =
      σ (value T χ x) := by
  let β := Lie.affineBaseChangeEquiv F Ω T.toGrp Ω
  let y := β.symm (σ • x)
  have hy : EquivariantCharacterValueDescent.inverseConjugate F Ω T σ y = β.symm x := by
    apply β.injective
    have h := EquivariantCharacterValueDescent.affineBaseChangeEquiv_inverseConjugate F Ω T σ y
    change β _ = σ⁻¹ • β y at h
    rw [h, MulEquiv.apply_symm_apply]
    rw [MulEquiv.apply_symm_apply, inv_smul_smul]
  have h := EquivariantCharacterValueDescent.characterValue_inverseConjugate F Ω T σ χ y
  rw [hy] at h
  exact σ.symm_apply_eq.mp h.symm

end Value

section Divisible

variable [CharZero F]

/-- The multiplicative group of the separable closure of a field of characteristic zero is
divisible. -/
@[instance_reducible]
def unitsDivisible : DivisibleBy (Additive (SeparableClosure F)ˣ) ℤ :=
  divisibleByOfSMulRightSurj _ _ fun {n} hn a => by
    have hm : (n.natAbs : Ω) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr hn
    have : NeZero (n.natAbs : Ω) := ⟨hm⟩
    obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq ((a.toMul : Ωˣ) : Ω) n.natAbs
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (Int.natAbs_ne_zero.mpr hn)] at hz
      exact (a.toMul).ne_zero hz.symm
    let v : Ωˣ := Units.mk0 z hz0
    have hv : v ^ n.natAbs = a.toMul := Units.ext (by simpa [v] using hz)
    rcases Int.natAbs_eq n with h | h
    · refine ⟨Additive.ofMul v, ?_⟩
      change Additive.ofMul (v ^ n) = a
      rw [h, zpow_natCast, hv]
      rfl
    · refine ⟨Additive.ofMul v⁻¹, ?_⟩
      change Additive.ofMul (v⁻¹ ^ n) = a
      rw [h, zpow_neg, inv_zpow, inv_inv, zpow_natCast, hv]
      rfl

variable (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Prescribed values on a linearly independent family of characters are attained at a
geometric point of a torus split over the separable closure. -/
theorem exists_value_eq (hT : IsSplitTorus ((BC).obj T).toGrp)
    (R : Set (characterLattice ((BC).obj T))) (hindep : LinearIndepOn ℤ id R) (w : R → Ωˣ) :
    ∃ b : affinePoints T.toGrp A, ∀ χ : R, value T χ.1 b = w χ := by
  let : DivisibleBy (Additive Ωˣ) ℤ := unitsDivisible
  let f : (R →₀ ℤ) →+ characterLattice ((BC).obj T) :=
    (Finsupp.linearCombination ℤ (fun χ : R => (χ : characterLattice ((BC).obj T)))).toAddMonoidHom
  have hf : Function.Injective f := hindep
  let g : (R →₀ ℤ) →+ Additive Ωˣ :=
    (Finsupp.linearCombination ℤ (fun χ : R => Additive.ofMul (w χ))).toAddMonoidHom
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive Ωˣ)).extension_property_addMonoidHom f hf g
  obtain ⟨t, ht⟩ := EquivariantCharacterValueDescent.exists_characterValue_eq hT h
  refine ⟨Lie.affineBaseChangeEquiv F Ω T.toGrp Ω t, fun χ => ?_⟩
  rw [value_apply, MulEquiv.symm_apply_apply, ht]
  have hχ := DFunLike.congr_fun hh (Finsupp.single χ 1)
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, f, g, LinearMap.toAddMonoidHom_coe,
    Finsupp.linearCombination_single, one_smul] at hχ
  rw [hχ]
  rfl

end Divisible

section Orbit

variable [CharZero F] (T : CommGroupScheme (Spec (CommRingCat.of F)))

attribute [local instance] characterLattice.absoluteMulAction

/-- A finite, Galois-stable, linearly independent set of geometric characters of a torus
split over the separable closure gives coordinates indexed by its Galois orbits: for each
orbit, the units over the embeddings of the field fixed by the stabilizer of a chosen member. -/
theorem exists_orbitCoordinates (hT : IsSplitTorus ((BC).obj T).toGrp)
    (hmt : IsMultiplicativeType T.toGrp) (R : Set (characterLattice ((BC).obj T)))
    (hRfin : R.Finite)
    (hstable : ∀ σ : Γ, ∀ χ ∈ R, characterLattice.galoisRepresentation F Ω T σ χ ∈ R)
    (hindep : LinearIndepOn ℤ id R) :
    ∃ (I : Type) (_ : Finite I) (L : I → IntermediateField F Ω)
      (_ : ∀ i, FiniteDimensional F (L i))
      (coord : ∀ i, affinePoints T.toGrp A →* RootOrbitUnits F (L i) Ω),
      (∀ i (σ : Γ) b, coord i (σ • b) = σ • coord i b) ∧
      Function.Surjective (fun b => fun i => coord i b) ∧
      ∀ b, (∀ i, coord i b = 1) ↔ ∀ χ ∈ R, value T χ b = 1 := by
  classical
  let I := {O : Set (characterLattice ((BC).obj T)) // ∃ χ ∈ R, O = MulAction.orbit Γ χ}
  have hIfin : Finite I := by
    have : Finite R := hRfin.to_subtype
    refine Finite.of_surjective (fun χ : R => (⟨MulAction.orbit Γ χ.1, χ.1, χ.2, rfl⟩ : I)) ?_
    rintro ⟨O, χ, hχ, rfl⟩
    exact ⟨⟨χ, hχ⟩, rfl⟩
  let r : I → characterLattice ((BC).obj T) := fun i => i.2.choose
  have hr : ∀ i, r i ∈ R := fun i => i.2.choose_spec.1
  have hrO : ∀ i : I, i.1 = MulAction.orbit Γ (r i) := fun i => i.2.choose_spec.2
  have hopen : ∀ i, IsOpen (MulAction.stabilizer Γ (r i) : Set Γ) := fun i =>
    characterLattice.absoluteCharacterStabilizer_isOpen T hmt (r i)
  have horbR : ∀ χ ∈ R, MulAction.orbit Γ χ ⊆ R := by
    rintro χ hχ _ ⟨σ, rfl⟩
    exact hstable σ χ hχ
  let L : I → IntermediateField F Ω := fun i => AbsoluteGalois.orbitField (r i)
  let e : ∀ i, (L i →ₐ[F] Ω) ≃ MulAction.orbit Γ (r i) := fun i =>
    AbsoluteGalois.orbitFieldEmbeddingEquiv (r i) (hopen i)
  have hdeg : ∀ i, FiniteDimensional F (L i) := by
    intro i
    have : Finite (MulAction.orbit Γ (r i)) := (hRfin.subset (horbR _ (hr i))).to_subtype
    have : Nonempty (MulAction.orbit Γ (r i)) := ⟨⟨r i, MulAction.mem_orbit_self _⟩⟩
    have hpos : 0 < Module.finrank F (L i) := by
      rw [AbsoluteGalois.finrank_orbitField (r i) (hopen i)]
      exact Nat.card_pos
    exact Module.finite_of_finrank_pos hpos
  let coord : ∀ i, affinePoints T.toGrp A →* RootOrbitUnits F (L i) Ω := fun i =>
    { toFun := fun b => RootOrbitUnits.coord.symm fun emb => value T (e i emb).1 b
      map_one' := RootOrbitUnits.coord.injective (funext fun emb => map_one (value T (e i emb).1))
      map_mul' := fun b b' => RootOrbitUnits.coord.injective
        (funext fun emb => map_mul (value T (e i emb).1) b b') }
  have hcoord : ∀ i b emb, RootOrbitUnits.coord (coord i b) emb = value T (e i emb).1 b :=
    fun _ _ _ => rfl
  refine ⟨I, hIfin, L, hdeg, coord, ?_, ?_, ?_⟩
  · intro i σ b
    apply RootOrbitUnits.ext
    intro emb
    rw [RootOrbitUnits.coord_smul, hcoord, hcoord]
    have h1 : (e i (σ.symm.toAlgHom.comp emb)).1 = σ⁻¹ • (e i emb).1 :=
      AbsoluteGalois.orbitFieldEmbeddingEquiv_comp (r i) (hopen i) σ⁻¹ emb
    rw [h1, ← value_action]
    congr 3
    exact (smul_inv_smul σ (e i emb).1).symm
  · intro u
    let iOf : R → I := fun χ => ⟨MulAction.orbit Γ χ.1, χ.1, χ.2, rfl⟩
    have hmem : ∀ χ : R, χ.1 ∈ MulAction.orbit Γ (r (iOf χ)) := fun χ => by
      rw [← hrO]
      exact MulAction.mem_orbit_self _
    let w : R → Ωˣ := fun χ =>
      RootOrbitUnits.coord (u (iOf χ)) ((e (iOf χ)).symm ⟨χ.1, hmem χ⟩)
    obtain ⟨b, hb⟩ := exists_value_eq T hT R hindep w
    refine ⟨b, funext fun i => ?_⟩
    apply RootOrbitUnits.coord.injective
    funext emb
    let χ : R := ⟨(e i emb).1, horbR _ (hr i) (e i emb).2⟩
    have hi : iOf χ = i :=
      Subtype.ext ((MulAction.orbit_eq_iff.mpr (e i emb).2).trans (hrO i).symm)
    change value T χ.1 b = _
    rw [hb χ]
    have key : ∀ (j : I) (_ : j = i) (hm : χ.1 ∈ MulAction.orbit Γ (r j)),
        RootOrbitUnits.coord (u j) ((e j).symm ⟨χ.1, hm⟩) = RootOrbitUnits.coord (u i) emb := by
      rintro j rfl hm
      rw [show (e j).symm ⟨χ.1, hm⟩ = emb from (Equiv.symm_apply_eq _).mpr (Subtype.ext rfl)]
    exact key _ hi _
  · intro b
    constructor
    · intro h χ hχ
      let i : I := ⟨MulAction.orbit Γ χ, χ, hχ, rfl⟩
      have hmem : χ ∈ MulAction.orbit Γ (r i) := by
        rw [← hrO i]
        exact MulAction.mem_orbit_self χ
      have h2 := congrArg (fun z => RootOrbitUnits.coord z ((e i).symm ⟨χ, hmem⟩)) (h i)
      simp only [hcoord, Equiv.apply_symm_apply] at h2
      exact h2
    · intro h i
      apply RootOrbitUnits.coord.injective
      funext emb
      exact h _ (horbR _ (hr i) (e i emb).2)

end Orbit

section Centralizer

variable [CharZero F]

local notation "P" => GroupScheme.baseChange (baseMap F (SeparableClosure F))

/-- A geometric point commuting with the geometric points of a maximal torus of a connected
reductive group is a geometric point of the torus. -/
theorem mem_range_of_forall_commute {H : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsConnectedReductive H) {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (s : S.toGrp ⟶ H) (hs : IsMaximalTorus s) (a : H.affinePoints A)
    (ha : ∀ b, Commute a (affinePointsTarget S.toGrp s A b)) :
    a ∈ (affinePointsTarget S.toGrp s A).range := by
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have : Smooth H.X.hom := hH.smooth
  have hK : IsConnectedReductive ((P).obj H) := hH.baseChange_fieldPoint _
  have : IsAffineHom ((P).obj H).X.hom := hK.isAffineHom
  let C := CommGroupScheme.baseChange (baseMap F (SeparableClosure F))
  let sK : (C.obj S).toGrp ⟶ (P).obj H := (P).map s
  have hsK : IsMaximalTorus sK := (maximalTorusBaseChange F Ω H S s hs.1 hs.2.1).mp hs
  have : Smooth (C.obj S).X.hom := hsK.1.smooth
  have : IsReduced (C.obj S).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field Ω _
      (C.obj S).X.hom
  let a' := (baseChangeCoeffEquiv F Ω H).symm a
  have hpt : ∀ z : rationalPoints (C.obj S).toGrp,
      baseChangeCoeffEquiv F Ω H (rationalPoints.map sK z) =
        affinePointsTarget S.toGrp s A (baseChangeCoeffEquiv F Ω S.toGrp z) :=
    fun z => baseChangeCoeffEquiv_map F Ω s z
  have hcomm : sK ≫ (((P).obj H).innerIso a').hom = sK := by
    apply Grp.hom_ext
    apply hom_ext_rationalPoints
    intro z
    apply (baseChangeCoeffEquiv F Ω H).injective
    have h1 : z ≫ (sK ≫ (((P).obj H).innerIso a').hom).hom.hom =
        rationalPoints.map (((P).obj H).innerIso a').hom (rationalPoints.map sK z) := by
      rw [rationalPoints.map_apply, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    have h2 : z ≫ sK.hom.hom = rationalPoints.map sK z := rfl
    rw [h1, h2, rationalPoints_map_innerIso]
    change baseChangeCoeffEquiv F Ω H (a' * _ * a'⁻¹) = _
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, hpt, (ha _).eq,
      mul_inv_cancel_right]
  have hmem : a' ∈ (torusCentralizer sK).carrier (Over.mk (𝟙 _)) :=
    (mem_torusCentralizer_base_iff sK a').mpr hcomm
  rw [maximalTorusCentralizer Ω ((P).obj H) hK _ sK hsK] at hmem
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp hmem
  refine ⟨baseChangeCoeffEquiv F Ω S.toGrp t, ?_⟩
  rw [← hpt]
  change baseChangeCoeffEquiv F Ω H (t ≫ sK.hom.hom) = a
  rw [ht, MulEquiv.apply_symm_apply]

end Centralizer

section Kernel

/-- A geometric point of the torus of Galois pinning data on which all simple roots are trivial
commutes with every geometric point of the group. -/
theorem commute_of_simpleRoots {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (d : GaloisPinningData F Ω G) (b : affinePoints d.torus.toGrp A)
    (hb : ∀ k ∈ d.base.support, value d.torus (d.rootDatum.root k) b = 1)
    (g : G.affinePoints A) :
    Commute (affinePointsTarget d.torus.toGrp d.inclusion A b) g := by
  classical
  let B := GroupScheme.baseChange (algebraBaseMap F Ω)
  let C := CommGroupScheme.baseChange (algebraBaseMap F Ω)
  have : IsAffineHom (B.obj G).X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F Ω))
    infer_instance
  let i : (C.obj d.torus).toGrp ⟶ B.obj G := B.map d.inclusion
  let U : Over (Spec (CommRingCat.of Ω)) :=
    (algSpec (CommRingCat.of Ω)).obj (Opposite.op (CommAlgCat.of Ω Ω))
  let β := Lie.affineBaseChangeEquiv F Ω d.torus.toGrp Ω
  let βG := Lie.affineBaseChangeEquiv F Ω G Ω
  let t : U ⟶ (C.obj d.torus).X := β.symm b
  have hinj : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom.hom := by
    intro x y h
    have := congrArg (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv.hom h
    simpa using this
  let pc := characterLattice.pointCharacters (C.obj d.torus) U t
  have hsimple : ∀ k ∈ d.base.support, pc (Multiplicative.ofAdd (d.rootDatum.root k)) = 1 := by
    intro k hk
    have h := hb k hk
    rw [value_apply, EquivariantCharacterValueDescent.characterValue_eq_pointCharacters] at h
    exact (map_eq_one_iff _ (Units.map_injective hinj)).mp h
  have hspan : ∀ α ∈ Submodule.span ℤ (d.rootDatum.root '' d.base.support),
      pc (Multiplicative.ofAdd α) = 1 := by
    intro α hα
    induction hα using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      exact hsimple k hk
    | zero => exact map_one pc
    | add x y _ _ hx hy => rw [ofAdd_add, map_mul, hx, hy, one_mul]
    | smul n x _ hx => rw [ofAdd_zsmul, map_zpow, hx, one_zpow]
  have hroot : ∀ α ∈ roots i, pc (Multiplicative.ofAdd α) = 1 := by
    intro α hα
    rw [← d.isRootDatum.2.1] at hα
    obtain ⟨k, rfl⟩ := hα
    exact hspan _ (d.base.root_mem_span_int k)
  have hc : t ≫ i.hom.hom ∈ (center (B.obj G)).carrier U :=
    (splitRootKernelCenter Ω (B.obj G) (C.obj d.torus) i d.isConnectedReductive d.isSplitTorus
      d.isMaximalTorus U (t ≫ i.hom.hom)).mpr ⟨t, rfl, hroot⟩
  have h1 := hc U (𝟙 U) (βG.symm g)
  rw [Category.id_comp] at h1
  have h2 := h1.map βG
  rw [MulEquiv.apply_symm_apply] at h2
  have h3 : βG (t ≫ i.hom.hom) = affinePointsTarget d.torus.toGrp d.inclusion A b := by
    rw [affinePointsTarget_apply]
    have := TorsionCoordinatesConjugator.affineBaseChangeEquiv_map (k := F) (K := Ω)
      d.inclusion.hom.hom t
    refine this.trans ?_
    rw [MulEquiv.apply_symm_apply]
  rw [h3] at h2
  exact h2

end Kernel

end Langlands.Endoscopy.Weighted.Unramified.TorsionCoordinatesAxis
