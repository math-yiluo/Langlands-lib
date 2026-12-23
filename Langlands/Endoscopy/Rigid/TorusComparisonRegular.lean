import Langlands.Endoscopy.Rigid.TorusComparisonLattice
import Langlands.Endoscopy.Rigid.LevelDeltaExt

/-! # Comparing the two cocycles on the regular torus -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ T.toGrp}
  {W : UExtension F K} {E : DExtension F K} {f : W.carrier →* E.carrier}
  {iota : TorusFamily W} {κ : KottwitzTorusFamily E}
  {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}

local notation "Pts" => affinePoints (CommGroupScheme.toGrp T) (CommAlgCat.of F K)

private def enlarge (x : RigidCocycle W Pts (pointSubgroup K z)) :
    RigidCocycle W Pts (pointSubgroup K (𝟙 T.toGrp)) := by
  refine ⟨x.val, ?_⟩
  obtain ⟨hc, φ, hφ, _, he⟩ := x.property
  exact ⟨hc, φ, hφ, fun u => ⟨φ u, basicTorus_id _⟩, he⟩

private theorem enlarge_class (x : RigidCocycle W Pts (pointSubgroup K z)) :
    schemeMap W z (𝟙 T.toGrp) (𝟙 T.toGrp) z (by simp) (RigidH1.mk W x) =
      RigidH1.mk W (enlarge x) := by
  apply Quotient.sound
  refine ⟨1, fun w => ?_⟩
  change x.val.val w = (1 : Pts)⁻¹ * affinePointsTarget T.toGrp (𝟙 T.toGrp)
    (CommAlgCat.of F K) (x.val.val w) * w • (1 : Pts)
  rw [basicTorus_id, smul_one, inv_one, one_mul, mul_one]

private theorem rigid_eq_of_restrict
    (hs : Subsingleton (SchemeRigidH1 W (torsionι T.toGrp (1 : ℤ))))
    (x y : RigidCocycle W Pts (pointSubgroup K (𝟙 T.toGrp)))
    (he : restrictCocycle W x = restrictCocycle W y) : RigidH1.mk W x = RigidH1.mk W y := by
  let A := pointSubgroup K (𝟙 T.toGrp)
  let B := pointSubgroup K (torsionι T.toGrp (1 : ℤ))
  let d := rigidMul W A x (rigidInv W A y)
  have hd (u : U F K) : d.val.val (W.incl u) = 1 := by
    change restrictCocycle W x u * (restrictCocycle W y u)⁻¹ = 1
    rw [he, mul_inv_cancel]
  let d' : RigidCocycle W Pts B :=
    ⟨d.val, d.property.1, 1, ⟨Level.base, 1, rfl⟩, fun _ => B.one_mem, hd⟩
  have hm : RigidH1.mk W d' = RigidH1.mk W (rigidOne W B) := hs.elim _ _
  apply mul_inv_eq_one.mp
  change RigidH1.mk W d = RigidH1.mk W (rigidOne W A)
  have hrel : rigidSetoid W Pts B d' (rigidOne W B) := Quotient.exact hm
  exact Quotient.sound (show rigidSetoid W Pts A d (rigidOne W A) from hrel)

private theorem restrict_equivariant (x : RigidCocycle W Pts (pointSubgroup K z))
    (σ : K ≃ₐ[F] K) (u : U F K) :
    restrictCocycle W x (σ • u) = σ • restrictCocycle W x u := by
  refine restrictCocycle_smul W ?_ (smul_mem_pointSubgroup z) x σ u
  intro g _
  exact Subgroup.mem_center_iff.mpr fun a => mul_comm a g

variable (N : OpenNormalSubgroup (K ≃ₐ[F] K))

local notation "degN" => Subgroup.index (N : Subgroup (K ≃ₐ[F] K))
local notation "levN" => Level.ofSubgroup N
local notation "objN" => torusTorsionObject T degN

private theorem eval_normDifference (y : Ylat F K T) (a : Kˣ) (ha : a ^ degN = 1) :
    cocharacterEvalHom (normDifference N y) a = cocharacterEvalHom (cocharacterNorm N y) a⁻¹ := by
  apply mul_right_cancel (b := cocharacterEvalHom (cocharacterNorm N y) a)
  rw [← cocharacterEvalHom_add, normDifference, sub_add_cancel, natCast_zsmul,
    cocharacterEvalHom_nsmul, ha, map_one, map_inv, inv_mul_cancel]

variable [CharZero F]

private theorem restrict_comparison (hf : IsPushoutMap W E f) (hκ : IsKottwitzTorusFamily E κ)
    (hT : IsTorus T.toGrp) (hs : SplitsAt T N) (y : Ylat F K T)
    (x : RigidCocycle W Pts (pointSubgroup K (torusTorsionObject T degN).z))
    (hx : CorrespondsAt (torusTorsionObject T degN).q levN (normDifference N y) (restrictCocycle W x))
    (c : {c // IsBasicCocycle E (𝟙 T.toGrp) c}) (hc : BasicH1.mk E _ c = κ T hT y) :
    restrictCocycle W x = restrictCocycle W (comparisonCocycle hf (𝟙 T.toGrp) c) := by
  obtain ⟨_, _, ψ, lam, hψ, hlam, hδ⟩ := hx
  have hl : lam = normDifference N y := by
    have hlam' : (degN : ℤ) • lam = (degN : ℤ) • normDifference N y :=
      (latticeMap_mul degN lam).symm.trans hlam
    exact ylat_smul_injective hT (by exact_mod_cast index_ne_zero_of_openNormal N) hlam'
  let χ := (cocharacterEvalHom (cocharacterNorm N y)).comp
    (invMonoidHom.comp (levelCharacter levN 1 (Level.ofSubgroup_dvd N)))
  have hχ : restrictCocycle W (comparisonCocycle hf (𝟙 T.toGrp) c) = χ.comp (levelProj levN) := by
    apply MonoidHom.ext
    intro u
    change c.val.val (f (W.incl u)) = _
    rw [hf.incl, hκ.newton T hT y N hs c hc]
    rfl
  rw [hψ, hχ]
  suffices ψ = χ by rw [this]
  apply levelDelta_ext
  · intro σ u
    have he := restrict_equivariant x σ u
    rw [hψ] at he
    exact he
  · intro σ u
    have he := restrict_equivariant (comparisonCocycle hf (𝟙 T.toGrp) c) σ u
    rw [hχ] at he
    exact he
  · intro a ha
    rw [hδ, hl]
    change cocharacterEvalHom (normDifference N y) a = cocharacterEvalHom (cocharacterNorm N y)
      (levelCharacter levN 1 (Level.ofSubgroup_dvd N) (levelDelta levN a ha))⁻¹
    rw [levelCharacter_delta]
    exact eval_normDifference N y a ha

/-- Comparison for the identity basis vector on the regular torus with its full
`[Γ:N]`-torsion subgroup. -/
theorem comparison_regular (hf : IsPushoutMap W E f) (hι : IsKalethaTorusFamily inv W iota)
    (hκ : IsKottwitzTorusFamily E κ) (hT : IsTorus T.toGrp) (hs : SplitsAt T N)
    (b : Module.Basis (Level.ofSubgroup N).Quot ℤ (Ylat F K T))
    (hb : ∀ (σ : K ≃ₐ[F] K) (a : (Level.ofSubgroup N).Quot),
      torusAction F K T σ (b a) = b (σ • a)) (hX : (torusTorsionObject T degN).IsValid K)
    (t : YbarPlusTor (K := K) (torusTorsionObject T degN).q) (ht : YbarPlus.mk (torusTorsionObject T degN).q (normDifference N (b 1)) = t.val) :
    schemeMap W (torusTorsionObject T degN).z (𝟙 T.toGrp) (𝟙 T.toGrp) (torusTorsionObject T degN).z
      (Category.comp_id _) (iota objN hX t) =
      comparisonMap hf (𝟙 T.toGrp) (κ T hT (b 1)) := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep (iota objN hX t)
  obtain ⟨c, hc⟩ := Quotient.exists_rep (κ T hT (b 1))
  have hcorr := hι.lifts objN hX t (normDifference N (b 1)) levN ht
    (fun σ hσ => hs σ hσ _) (normDifference_regular_norm N b hb)
    ⟨_, latticeMap_mul degN (normDifference N (b 1))⟩ x hx
  have he := restrict_comparison N hf hκ hT hs (b 1) x hcorr c hc
  rw [← hx, ← hc]
  refine (enlarge_class (T := T) (z := (torusTorsionObject T degN).z) x).trans ?_
  exact rigid_eq_of_restrict (regular_torus_subsingleton N b hb W iota hT) (enlarge x)
    (comparisonCocycle hf (𝟙 T.toGrp) c) he

end Langlands.Endoscopy.Rigid
