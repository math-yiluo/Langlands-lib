import Langlands.Endoscopy.Rigid.Pairing
import Langlands.Endoscopy.Rigid.TorusTateNakayama.Nonarchimedean
import Langlands.Endoscopy.Rigid.TorusTateNakayama.FundamentalCocycle
import Langlands.Endoscopy.Rigid.TorusTorsionObject
import Langlands.Endoscopy.Rigid.TorusIotaMap
import Langlands.Endoscopy.Rigid.TorusIotaSurjective
import Langlands.Endoscopy.Rigid.TorusRigidCocycle

/-! # The rigid pairing on classes inflated from `H¹(F, S)` -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open _root_.CategoryTheory.CartesianMonoidalCategory
open Representation Multiplicative LocalDuality
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section TrivialObject

/-- The object `[1 → S]` of Kaletha's category, presented as the quotient of `S` by its
`1`-torsion. -/
abbrev trivialTorusObject (S : CommGroupScheme (Spec (CommRingCat.of F))) : TorusObject F :=
  torusTorsionObject S 1

theorem trivialTorusObject_pointSubgroup (S : CommGroupScheme (Spec (CommRingCat.of F))) :
    pointSubgroup K (trivialTorusObject S).z = ⊥ := by
  ext g
  rw [Subgroup.mem_bot]
  exact (torusTorsion_ker (T := S) 1 g).trans (by rw [pow_one])

theorem latticeMap_trivialTorusObject (S : CommGroupScheme (Spec (CommRingCat.of F)))
    (y : Ylat F K S) : latticeMap (K := K) (trivialTorusObject S).q y = y := by
  change latticeMap (((1 : ℕ) : ℤ) • 𝟙 S) y = y
  rw [latticeMap_mul, Nat.cast_one, one_smul]

/-- The trivial homomorphism from the `1`-torsion of `S` to a group scheme `Z`. -/
def trivialTorusObjectHom (S : CommGroupScheme (Spec (CommRingCat.of F)))
    (Z : GroupScheme (Spec (CommRingCat.of F))) : (trivialTorusObject S).Z ⟶ Z :=
  Grp.homMk (toUnit _ ≫ η[Z.X])

theorem trivialTorusObjectHom_comp (S : CommGroupScheme (Spec (CommRingCat.of F)))
    {Z : GroupScheme (Spec (CommRingCat.of F))} (z : Z ⟶ S.toGrp) :
    (trivialTorusObject S).z ≫ CommGroupScheme.groupHom (𝟙 S) =
      trivialTorusObjectHom S Z ≫ z := by
  apply _root_.Langlands.GroupScheme.hom_ext_points
  intro U x
  let y : U ⟶ S.X := x ≫ (torsionι S.toGrp 1).hom.hom
  have hmem : y ∈
      (SubgroupFunctor.range (kernelι (multiplication S.toGrp ((1 : ℕ) : ℤ)))).carrier U :=
    ⟨x, rfl⟩
  rw [mem_range_kernelι_iff, points_multiplication, zpow_natCast, pow_one] at hmem
  have h1 : x ≫ ((trivialTorusObject S).z ≫ CommGroupScheme.groupHom (𝟙 S)).hom.hom = 1 := by
    change y ≫ 𝟙 _ = 1
    rw [Category.comp_id]
    exact hmem
  have h2 : x ≫ (trivialTorusObjectHom S Z ≫ z).hom.hom = 1 := by
    change x ≫ (toUnit _ ≫ η[Z.X]) ≫ z.hom.hom = 1
    rw [Category.assoc, IsMonHom.one_hom, ← Category.assoc, comp_toUnit]
    rfl
  rw [h1, h2]

end TrivialObject

section Torsion

/-- The kernel of the projection of `Y = X_*(S)` onto its Galois coinvariants is carried by
`q_*` into `I Y ⊆ Ȳ`. -/
theorem latticeMap_mem_augmentationImage {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))}
    (q : S ⟶ Sbar) {m : Ylat F K S} (hm : m ∈ Coinvariants.ker (torusAction F K S)) :
    latticeMap q m ∈ augmentationImage (K := K) q := by
  rw [augmentationImage_eq_map]
  refine Submodule.mem_map_of_mem ((Submodule.span_le.mpr ?_) hm)
  rintro _ ⟨⟨σ, y⟩, rfl⟩
  exact Submodule.subset_span ⟨σ, y, rfl⟩

end Torsion

section Comparison

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsSepClosure F K] [IsGalois F K]

/-- On the image of the inflation `H¹(F, S) → H¹(u → W, Z → S)`, the pairing of Kaletha's
Corollary 5.4 is the Tate–Nakayama pairing: if `κ` is the character of `X_*(S)` obtained from
`ṡ ∈ [Ŝ̄]⁺` through `X_*(S) → X_*(S̄) → Ȳ_+`, then `⟨infl x, ṡ⟩` is the value of the
Tate–Nakayama pairing of `x` with `κ`. -/
theorem torusPairing_schemeInflation
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : ∀ y, inv y = GaloisCohomology.Local.invariant F K y)
    {W : UExtension F K} {iotaT : TorusFamily W} (hiota : IsKalethaTorusFamily inv W iotaT)
    (X : TorusObject F) (hX : X.IsValid K) (x : TorusH1 F K X.S)
    (s : TorusDualPlus (K := K) X) (κ : fixedDual (torusAction F K X.S))
    (hκ : ∀ lam : Ylat F K X.S,
      κ.val (ofAdd lam) = s (ofAdd (YbarPlus.mk X.q (latticeMap X.q lam))))
    {v : ℂˣ} (hv : HasTorusValue F K X.S κ x v) :
    torusPairing iotaT X hX (schemeInflation W X.z x) s = v := by
  obtain rfl : inv = GaloisCohomology.Local.invariant F K := funext hinv
  obtain ⟨d, hd⟩ := exists_isTorusClassMap (K := K) X.S hX.isTorus
  have hv' : torsionRestriction (torusAction F K X.S) κ (d x) = v := (hd κ x v).mpr hv
  set ξ : TorsionCoinvariants (torusAction F K X.S) := (d x).toAdd with hξ
  obtain ⟨lam, hlam⟩ := Coinvariants.mk_surjective (torusAction F K X.S) ξ.val
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_fixing (K := K) X.S hX.isTorus
  let i : Level F K := ⟨N, 1⟩
  obtain ⟨c, hc⟩ := i.exists_isFundamentalCocycle_invariant
  obtain ⟨zc, hzc, hzv, hzx⟩ := IsTorusClassMap.tateNakayama hX.isTorus hd i c hc hN ξ lam hlam
  have hxz : x = lcClass zc hzc := by
    rw [← hzx, hξ, ofAdd_toAdd, MulEquiv.symm_apply_apply]
  -- the object `[1 → S]` and its morphism to `[Z → S]`
  let X₀ := trivialTorusObject X.S
  have hX₀ : X₀.IsValid K := torusTorsionObject_valid hX.isTorus one_pos
  have hlam₀ : latticeMap (K := K) X₀.q lam = lam := latticeMap_trivialTorusObject X.S lam
  have htor : Coinvariants.mk (torusAction F K X.S) lam ∈
      Submodule.torsion ℤ (Coinvariants (torusAction F K X.S)) := by
    rw [hlam]
    exact ξ.property
  let y₀ : YbarPlusTor (K := K) X₀.q :=
    ⟨YbarPlus.mk X₀.q (latticeMap X₀.q lam), ybarPlus_mk_latticeMap_mem_torsion (q := X₀.q) htor⟩
  let y' : YbarPlusTor (K := K) X.q :=
    ⟨YbarPlus.mk X.q (latticeMap X.q (latticeMap X₀.q lam)),
      ybarPlus_mk_latticeMap_mem_torsion (q := X.q) (by rw [hlam₀]; exact htor)⟩
  obtain ⟨x₀, ⟨zc₀, hzc₀, hzx₀⟩, hiota₀⟩ := hiota.tateNakayama X₀ hX₀
    (trivialTorusObject_pointSubgroup X.S) y₀ lam rfl i c hc hN
  have hq : X₀.q ≫ X.q = 𝟙 X.S ≫ X.q := by
    change (((1 : ℕ) : ℤ) • 𝟙 X.S) ≫ X.q = _
    rw [Nat.cast_one, one_zsmul]
  have hnat := hiota.natural X₀ X hX₀ hX (𝟙 X.S) X.q (trivialTorusObjectHom X.S X.Z)
    (trivialTorusObjectHom_comp X.S X.z) hq y₀ y' (latticeMap X₀.q lam) rfl rfl
  have hx₀ : x₀ = x := by
    rw [hxz]
    apply Subtype.ext
    change x₀.val = Quotient.mk _ zc
    rw [← hzx₀]
    exact congrArg _ (Subtype.ext (hzc₀.trans hzv.symm))
  have hxval : Quotient.mk (cohomologySetoid _ _) zc = x.val := by
    rw [hxz]
    rfl
  have hkey : iotaT X hX y' = schemeInflation W X.z x := by
    rw [hnat, hiota₀, hx₀, schemeInflation, schemeInflation, inflation_eq_mk (W := W) x zc hzc hxval,
      inflation_eq_mk (W := W) x zc hzc hxval]
    refine congrArg (RigidH1.mk W) (Subtype.ext (Subtype.ext (funext fun w => ?_)))
    change zc.val (W.proj w) ≫ (CommGroupScheme.groupHom (𝟙 X.S)).hom.hom = zc.val (W.proj w)
    exact Category.comp_id _
  rw [torusPairing, ← hkey, Equiv.symm_apply_apply]
  change s (ofAdd (YbarPlus.mk X.q (latticeMap X.q (latticeMap X₀.q lam)))) = v
  rw [← hκ, hlam₀, ← hv']
  change κ.val (ofAdd lam) = onCoinvariants _ κ (ofAdd ξ.val)
  rw [← hlam]
  rfl

end Comparison

end Langlands.Endoscopy.Rigid
