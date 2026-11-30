import Langlands.Global.AdelicNestedParabolicHalfModulus
import Langlands.Global.AdelicNormalizedNestedLeviL2

/-! # Square integrability of the normalized slices on an intrinsic Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  InducedInnerProductIntegrable

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (h : I ≤ J)
  {K : Subgroup (AdelicGroupPoints F G)} {N d : ℕ}
  (rho : MatrixRepresentation G (Fin N)) (hsG : SmoothOfRelativeDimension d G.X.hom)

local notation "M" => fam.M J
local notation "MG" => fam.l J ≫ fam.p J
local notation "KM" => K.comap (ContinuousMonoidHom.toMonoidHom (map F M G MG))
local notation "low" => fam.intrinsicStandardFamily J
local notation "L" => fam.intrinsicStandardIndex J I h
local notation "hsM" => fam.leviSmooth J
local notation "calcG" => adelicDifferentialCommutator_of_smooth F G hsG
local notation "calcM" => adelicDifferentialCommutator_of_smooth F M hsM

/-- With compatible compact subgroups, normalized slices of an ambient square-integrable
inducing form are square-integrable inducing forms for the intrinsic standard parabolic. -/
def IntrinsicNormalizedLeviSliceL2Statement : Prop :=
  ∀ (hKmax : IsMaximalCompactSubgroup F G K) (hKM : IsMaximalCompactSubgroup F M KM),
    IsIwasawaCompact (fam.p fam.bot) K →
    (∀ S, IsMaximalCompactSubgroup F (fam.M S)
      (K.comap (map F (fam.M S) G (fam.l S ≫ fam.p S)).toMonoidHom)) →
    IsClosedSubgroup rho →
    ∀ (ψ : AdelicGroupPoints F G → ℂ),
      IsSquareIntegrableInducedForm K hKmax.1 rho hsG calcG (fam.p I) (fam.iU I) (fam.l I) ψ →
      ∀ k : K, IsSquareIntegrableInducedForm KM hKM.1 (rho.restrict MG) hsM calcM
        ((low).p L) ((low).iU L) ((low).l L)
        (fun m => normalizedLeviValue (fam.p J) (fam.l J) ψ m k.val)

set_option maxHeartbeats 3000000 in
theorem intrinsicNormalizedLeviSliceL2 :
    IntrinsicNormalizedLeviSliceL2Statement (fam := fam) (K := K) h rho hsG := by
  intro hKmax hKM hbot hKLevi hrho ψ hψ k
  obtain ⟨t⟩ := fam.standardNestedLeviParabolic I J h
  let t' := t.intrinsicPresentation h
  let : IsAffine t'.P.X.left := (low).affineP L
  let : LocallyOfFiniteType t'.P.X.hom := (low).finiteTypeP L
  let : IsAffine t'.M.X.left := (low).affineM L
  let : LocallyOfFiniteType t'.M.X.hom := (low).finiteTypeM L
  obtain ⟨c, hc⟩ := t.exists_intrinsicPresentation_leviIso h
  obtain ⟨b, hb, hδ⟩ := fam.nestedParabolicHalfModulus h
  let b' : t'.P ⟶ fam.P I := b
  change (t'.l ≫ t'.p) ≫ MG = c.hom ≫ fam.l I ≫ fam.p I at hc
  change b' ≫ fam.p I = t'.p ≫ MG at hb
  have hbc : t'.l ≫ b' = c.hom ≫ fam.l I := by
    let : Mono (fam.p I).hom.hom.left := ((fam.isCompatible I).parabolic.isClosedSubgroup).mono
    let : Mono (fam.p I).hom.hom := Over.mono_of_mono_left _
    let : Mono (fam.p I) := (Grp.forget _).mono_of_mono_map
      (inferInstance : Mono (fam.p I).hom.hom)
    apply (cancel_mono (fam.p I)).mp
    rw [Category.assoc, hb]
    simpa only [Category.assoc] using hc
  apply t'.normalizedNestedLeviL2 rho hsG hsM h hKmax hKM.1 hbot hKLevi hrho (fun _ hx => hx) c hc _ ψ hψ k
  intro m
  have he := hδ (map F t'.M t'.P t'.l m)
  change fam.halfModulus I (map F t'.P _ b' (map F t'.M t'.P t'.l m)) =
    fam.halfModulus J (map F _ _ (t'.p ≫ fam.l J) (map F t'.M t'.P t'.l m)) *
      parameterPower F t'.P (halfModulusParameter F t'.P) (map F t'.M t'.P t'.l m) at he
  rw [← map_comp_apply_of_hom (p := b'), hbc, map_comp_apply_of_hom (p := fam.l J) t'.p,
    ← map_comp_apply_of_hom (p := t'.p)] at he
  exact he

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
