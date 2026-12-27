import Langlands.Endoscopy.Rigid.Reductive.NormLattice
import Langlands.Endoscopy.Rigid.ReductiveLatticeMap
import Langlands.Endoscopy.LocalDuality.RegularKernelProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupCentralTorusProof

/-! # Lifting norm-zero representatives through regular z-extensions -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.ReductiveLattice

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup GroupScheme.TorusPointsTensorGalois
open LocalDuality PairingKernel BrauerComparison GaloisCohomology
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F K E : Type u} [Field F] [Field K] [Field E] [Algebra F K] [Algebra F E]
  {Z : CommGroupScheme (Spec (CommRingCat.of F))}

/-- On each free orbit of characters, support the preimage at its identity coordinate. -/
theorem regular_norm_finite [Fintype Gal(E/F)] (hz : HasRegularBasis F E Z)
    (x : Ylat F E Z) (hx : ∀ σ, (latticeRepresentation F E Z).ρ σ x = x) :
    ∃ z : Ylat F E Z, (latticeRepresentation F E Z).ρ.norm z = x := by
  classical
  obtain ⟨hs, I, _, b, hb⟩ := hz
  let p := latticePairing (baseChanged F E Z)
  let v (t : Gal(E/F) × I) : ℤ := if t.1 = 1 then p (b t) x else 0
  obtain ⟨z, hz⟩ := hs.isPerfPair_latticePairing.bijective_right.surjective (b.constr ℤ v)
  have hz' (t : Gal(E/F) × I) : p (b t) z = v t := by
    exact (LinearMap.congr_fun hz (b t)).trans (b.constr_basis ℤ v t)
  refine ⟨z, ?_⟩
  rw [Representation.norm, LinearMap.sum_apply]
  apply hs.isPerfPair_latticePairing.bijective_right.injective
  apply b.ext
  rintro ⟨τ, i⟩
  change p (b (τ, i)) (∑ σ : Gal(E/F), cocharacterLattice.galoisRepresentation F E Z σ z) =
    p (b (τ, i)) x
  rw [map_sum, Finset.sum_eq_single τ]
  · have he := latticePairing_galoisRepresentation F E Z τ (b (1, i)) x
    have hx' : cocharacterLattice.galoisRepresentation F E Z τ x = x := hx τ
    rw [hx', hb, mul_one] at he
    have he' := latticePairing_galoisRepresentation F E Z τ (b (1, i)) z
    rw [hb, mul_one] at he'
    exact he'.trans ((hz' (1, i)).trans ((ite_eq_left rfl).trans he.symm))
  · intro σ _ hσ
    change latticePairing _ _ _ = 0
    rw [latticePairing_galoisRepresentation_right, hb, hz']
    exact ite_eq_right (show σ⁻¹ * τ ≠ 1 from mt inv_mul_eq_one.mp hσ)
  · simp

variable [IsSepClosure F K]

/-- Pass from the finite Galois field to the geometric cocharacter lattice. -/
theorem regular_norm (N : OpenNormalSubgroup Gal(K/F))
    (hz : HasRegularBasis F (galoisFixedStage F K N) Z) :
    SplitsAt Z N ∧ ∀ x : Ylat F K Z, (∀ σ, torusAction F K Z σ x = x) →
      ∃ z, cocharacterNorm N z = x := by
  classical
  let E := galoisFixedStage F K N
  let : Fintype Gal(E/F) := Fintype.ofFinite _
  have he := cocharacterLattice.towerExtension_bijective F E K Z hz.1
  constructor
  · intro σ hσ x
    obtain ⟨y, rfl⟩ := he.surjective x
    have hm : (σ : (Level.ofSubgroup N).Quot) = 1 := by
      rw [QuotientGroup.eq_one_iff]
      exact hσ
    have h1 : (AlgEquiv.restrictNormalHom E : Gal(K/F) →* Gal(E/F)) σ = 1 :=
      (congrArg (KottwitzFields.equiv N) hm).trans (map_one _)
    rw [← KottwitzSplit.ext_act F E K Z hz.1, h1, map_one, Module.End.one_apply]
  · intro x hx
    obtain ⟨y, rfl⟩ := he.surjective x
    have hy (τ : Gal(E/F)) : (latticeRepresentation F E Z).ρ τ y = y := by
      obtain ⟨σ, rfl⟩ := (AlgEquiv.restrictNormalHom_surjective K :
        Function.Surjective (AlgEquiv.restrictNormalHom (F := F) (K₁ := K) E)) τ
      apply he.injective
      rw [KottwitzSplit.ext_act F E K Z hz.1, hx]
    obtain ⟨z, hz'⟩ := regular_norm_finite hz y hy
    exact ⟨_, (KottwitzFields.norm_eq (N := N) hz.1 z).trans
      (congrArg (cocharacterLattice.towerExtension F E K Z) hz')⟩

variable {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)

local notation "π" => fundamentalGroupGalois F G K hG

/-- A regular kernel at the given splitting level allows norm-zero lifts
through the projection on algebraic fundamental groups. -/
theorem lift_regular (i : Level F K)
    (hi : ∀ σ ∈ (i.subgroup : Subgroup Gal(K/F)), ∀ m, π σ m = m)
    (x : fundamentalGroup F G K hG) (hx : levelNorm π i x = 0)
    (t : ZExtension G) (ht : HasRegularBasis F (galoisFixedStage F K i.subgroup) t.Z) :
    ∃ y : fundamentalGroup F t.H K t.isZExtension.source_reductive,
      fundamentalGroupMap F K t.H G t.isZExtension.source_reductive hG t.p y = x ∧
      y ∈ normKernel (fundamentalGroupGalois F t.H K t.isZExtension.source_reductive)
        (exists_level_fixes_fundamental t.isZExtension.source_reductive) := by
  have hZ := t.isZExtension.induced.isTorus
  have hH := t.isZExtension.source_reductive
  let a := torusFundamentalMap F K t.Z hZ t.H hH t.i
  let p := fundamentalMap (K := K) hH hG t.p
  obtain ⟨hi', hp, he⟩ := centralTorusFundamentalExactness.zExtension F K t
  have hc := (torusFundamental F K t.Z hZ).1
  have ha : Function.Injective a := hi'.comp hc.1
  have he' : LinearMap.range a.toLinearMap = LinearMap.ker p.toLinearMap := by
    change LinearMap.range a.toLinearMap = LinearMap.ker
      (fundamentalGroupMap F K t.H G hH hG t.p)
    rw [← he]
    ext m
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨torusToFundamental F K t.Z hZ z, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨w, rfl⟩ := hc.2 z
      exact ⟨w, rfl⟩
  obtain ⟨j, hj⟩ := exists_level_fixes_fundamental (K := K) hH
  obtain ⟨hs, hn⟩ := regular_norm i.subgroup ht
  have : Module.IsTorsionFree ℤ (Ylat F K t.Z) :=
    RationalCocharacterLift.torsionFree_cocharacterLattice K (IsTorus.baseChange (K := K) hZ)
  have hn' (z : Ylat F K t.Z) (hz : ∀ σ, torusAction F K t.Z σ z = z) :
      ∃ w, levelNorm (torusAction F K t.Z) i w = z := by
    obtain ⟨w, hw⟩ := hn z hz
    exact ⟨w, (levelNorm_apply _ _ _).trans hw⟩
  obtain ⟨hs', y, hy, hy'⟩ := lift_norm_zero a p ha he' hp i j hs hi hj hn' x hx
  exact ⟨y, hy, i, hs', hy'⟩

/-- Every norm-zero representative lifts after choosing a sufficiently fine
splitting field for the regular kernel. -/
theorem exists_zLift {X : ReductiveObject F} (hX : X.IsValid K)
    (x : fundamentalGroup F X.Gbar K hX.reductive_bar) (hx : IsNormZero hX x) :
    ∃ (t : ZExtension X.Gbar) (y : fundamentalGroup F t.H K t.isZExtension.source_reductive),
      fundamentalGroupMap F K t.H X.Gbar t.isZExtension.source_reductive hX.reductive_bar t.p y = x ∧
      y ∈ normKernel (fundamentalGroupGalois F t.H K t.isZExtension.source_reductive)
        (exists_level_fixes_fundamental t.isZExtension.source_reductive) := by
  obtain ⟨i, hi, hx⟩ := hx
  obtain ⟨S, hS, hreg⟩ := regularZExtension F X.Gbar hX.reductive_bar
  obtain ⟨N, hN⟩ := KottwitzFields.exists_level (K := K) (S := S) hS
  let j := i.sup (Level.ofSubgroup N)
  have hij : i ≤ j := Level.le_sup_left _ _
  have hs : SplitsAt S j.subgroup := hN.mono (Level.le_sup_right i (Level.ofSubgroup N)).1
  obtain ⟨t, ht⟩ := hreg (galoisFixedStage F K j.subgroup) (KottwitzFields.split hS hs)
  refine ⟨t, lift_regular hX.reductive_bar j (fun σ hσ => hi σ (hij.1 hσ)) x ?_ t ht⟩
  exact levelNorm_zero_refine _ hij hi ((levelNorm_apply _ i x).trans hx)

end Langlands.Endoscopy.Rigid.ReductiveLattice
