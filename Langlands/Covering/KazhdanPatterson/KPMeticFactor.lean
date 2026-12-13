import Langlands.Covering.KazhdanPatterson.KPWeakLinearLiftUniquenessStatement
import Langlands.Covering.KazhdanPatterson.KPTemperedProductScalars
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact
import Langlands.Covering.KazhdanPatterson.KPMetaplecticCorrespondenceStatement

set_option autoImplicit false
noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar)
open NormalizedTwoCocycle.Extension (projection inl projection_inl)
open MeasureTheory Classification JacquetLanglands

attribute [local instance] trivialCoefficientAction
open NormalizedTwoCocycle.Extension (sectionMap inl_injective)
/-- Genuine irreducible essentially square-integrable factor of a metic lift. -/
abbrev KPMeticFactor {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    {n r : ℕ} (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (P : KPGenuineSmoothRep.{0,0} G D.topology ε) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  let Q := G.Extension ⧸ Subgroup.center G.Extension
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  P.obj.IsIrreducible ∧ ∀ (μ : Measure Q) [μ.IsHaarMeasure], P.obj.IsEssentiallySquareIntegrableModuloCenter μ
section Extension
open GeneralLinear.Iwasawa (diagonalUnits)
variable {F : Type} [Field F] {n r : ℕ}
  (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  (hd : ∀ t u : Fin r → Fˣ, G (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
private theorem extend_metic_character {A B : Type} [Group A] [Group B]
    (hcomm : ∀ a b : B, a * b = b * a) (f : A →* B) (χ : A →* ℂˣ)
    (h : f.ker ≤ χ.ker) : ∃ ψ : B →* ℂˣ, ∀ x, ψ (f x) = χ x := by
  have hk : f.rangeRestrict.ker ≤ χ.ker := by
    intro x hx
    exact h (show f x = 1 from congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
  let θ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨χ, hk⟩
  have he (x : A) : θ (f.rangeRestrict x) = χ x :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hc (x y : B) : x * y * x⁻¹ * y⁻¹ ∈ (⊥ : Subgroup B) := by
    rw [hcomm x y, mul_inv_cancel_right, mul_inv_cancel]
    exact Subgroup.one_mem _
  obtain ⟨ψ, hp, -⟩ := CommutatorTwistModel.exists_extend_character (E := ℂ) ⊥ f.range hc θ
    (fun z hz => by rw [show z = 1 from Subtype.ext (Subgroup.mem_bot.mp hz), map_one])
  exact ⟨ψ, fun x => (hp (f.rangeRestrict x)).trans (he x)⟩

include hd hA in
/-- A scalar character trivial on `μₙ` extends with prescribed genuineness. -/
theorem exists_kp_metic_center_extension [NeZero n] (hr : 0 < r)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ω : Fˣ →* ℂˣ)
    (hm : ∀ ζ : rootsOfUnity n F, ω ζ = 1) :
    ∃ ωt : Subgroup.center G.Extension →* ℂˣ,
      (∀ a, ωt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) ∧
      ∀ x, ωt ⟨_, scalarPowerLift_mem_center G n hA x⟩ = ω x := by
  let Z := Subgroup.center G.Extension
  have hcomm (a b : Z) : a * b = b * a := Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val)
  let f : (rootsOfUnity n F × Fˣ) →* Z := {
    toFun p := ⟨inl G p.1 * scalarPowerLift G n p.2,
      Z.mul_mem (G.inl_mem_center _) (scalarPowerLift_mem_center G n hA _)⟩
    map_one' := by
      apply Subtype.ext
      change inl G 1 * sectionMap G (scalar ((1 : Fˣ) ^ n)) = 1
      rw [map_one, one_mul, one_pow, map_one]
      rfl
    map_mul' := by
      rintro ⟨a,x⟩ ⟨b,y⟩
      apply Subtype.ext
      change inl G (a * b) * scalarPowerLift G n (x * y) =
        inl G a * scalarPowerLift G n x * (inl G b * scalarPowerLift G n y)
      rw [map_mul, kp_scalarPowerLift_mul G hA hd, mul_assoc, mul_assoc, ← mul_assoc (inl G b),
        ← Subgroup.mem_center_iff.mp (G.inl_mem_center b) (scalarPowerLift G n x), mul_assoc] }
  let χ := ε.val.coprod ω
  have hk : f.ker ≤ χ.ker := by
    rintro ⟨a,x⟩ hx
    have he : inl G a * scalarPowerLift G n x = 1 :=
      congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    have hp := congrArg (projection G) he
    rw [map_mul, projection_inl, one_mul, projection_scalarPowerLift, map_one] at hp
    have hx' : x ^ n = 1 := (GeneralLinear.scalarEmbedding (R := F) hr).injective
      (hp.trans (map_one scalar).symm)
    unfold scalarPowerLift at he
    rw [hx', map_one, show sectionMap G 1 = 1 from rfl, mul_one] at he
    have ha := inl_injective G (he.trans (map_one _).symm)
    change ε.val a * ω x = 1
    rw [ha, map_one, one_mul]
    exact hm ⟨x, hx'⟩
  obtain ⟨ωt, ht⟩ := extend_metic_character hcomm f χ hk
  refine ⟨ωt, ?_, ?_⟩
  · intro a
    have he : f (a,1) = ⟨inl G a, G.inl_mem_center a⟩ := by
      apply Subtype.ext
      change inl G a * sectionMap G (scalar ((1 : Fˣ) ^ n)) = inl G a
      rw [one_pow, map_one, show sectionMap G 1 = 1 from rfl, mul_one]
    rw [← he, ht]
    exact (show ε.val a * ω 1 = ε.val a by rw [map_one, mul_one])
  · intro x
    have he : f (1,x) = ⟨_, scalarPowerLift_mem_center G n hA x⟩ := by
      apply Subtype.ext
      change inl G 1 * scalarPowerLift G n x = scalarPowerLift G n x
      rw [map_one, one_mul]
    rw [← he, ht]
    exact (show ε.val 1 * ω x = ω x by rw [map_one, one_mul])

end Extension

/-- Carry a scalar character along an equivalence of actions. -/
theorem meticScalar_of_equiv {G C V W : Type} [Group G] [Group C]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ G V} {ρ : Representation ℂ G W} {z : C →* G} {ω : C →* ℂˣ}
    (e : π.Equiv ρ) (hs : HasScalarCharacter π z ω) : HasScalarCharacter ρ z ω := by
  intro a w
  obtain ⟨v,rfl⟩ := e.toLinearEquiv.surjective w
  have he := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (z a) v
  rw [hs a v, map_smul] at he
  exact he.symm

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
section Hilbert
variable [CharZero F]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "Kₕ" => (fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
local notation "Gₕ" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (Kₕ s) (determinantTwist H c))
include hH hψ

/-- The correspondence supplies a genuine factor above each metic ordinary factor. -/
theorem exists_kpMeticFactor (hm : KPMetaplecticCorrespondenceStatement)
    {r : ℕ} (hr : 0 < r) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear r F) V) (ω : Fˣ →* ℂˣ)
    (hi : ρ.IsIrreducible) (hs : IsEssentiallySquareIntegrable ρ) (hω : HasScalarCharacter ρ scalar ω)
    (ht : ∀ a : rootsOfUnity n F, ω a = 1) :
    ∃ P : KPGenuineSmoothRep.{0,0} (Gₕ r) (D r).topology ε, KPMeticFactor (Gₕ r) (D r) ε P ∧
      letI := (D r).topology
      IsKPCharacterLift hn (Kₕ r) H c (D r) ε P.obj.representation ρ := by
  let := (D r).topology
  let := (D r).isTopologicalGroup
  have hd := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ r
  obtain ⟨χ,hg,hp⟩ := exists_kp_metic_center_extension (Gₕ r) hA hd hr ε ω ht
  obtain ⟨P, ⟨hiP,hsP,-⟩, hl, -⟩ := (hm F n hζ hn hA H hH r hr c (hc r) (ψ r)
    (hψ r) (D r) ε ω χ hg hp).1 V ρ ⟨hi,hs,hω⟩
  exact ⟨P, ⟨hiP,hsP⟩,hl⟩

open CategoryTheory

set_option maxHeartbeats 800000 in
/-- Any given lift of the ordinary factor determines the compatible genuine central
character. Among factors with this central character it is unique up to isomorphism. -/
theorem KPMeticFactor.compatible (hm : KPMetaplecticCorrespondenceStatement)
    (hu : KPWeakLinearLiftUniquenessStatement) {r : ℕ} (hr : 0 < r)
    (P : KPGenuineSmoothRep.{0,0} (Gₕ r) (D r).topology ε) (hP : KPMeticFactor (Gₕ r) (D r) ε P)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear r F) V) (ω : Fˣ →* ℂˣ)
    (hi : ρ.IsIrreducible) (hs : IsEssentiallySquareIntegrable ρ) (hω : HasScalarCharacter ρ scalar ω)
    (ht : ∀ a : rootsOfUnity n F, ω a = 1) :
    letI := (D r).topology
    IsKPCharacterLift hn (Kₕ r) H c (D r) ε P.obj.representation ρ →
    ∃ χ : Subgroup.center (Gₕ r).Extension →* ℂˣ,
      (∀ a, χ ⟨inl (Gₕ r) a, (Gₕ r).inl_mem_center a⟩ = ε.val a) ∧
      (∀ x, χ ⟨_, scalarPowerLift_mem_center (Gₕ r) n hA x⟩ = ω x) ∧
      HasScalarCharacter P.obj.representation (Subgroup.center (Gₕ r).Extension).subtype χ ∧
      ∀ P' : KPGenuineSmoothRep.{0,0} (Gₕ r) (D r).topology ε,
        KPMeticFactor (Gₕ r) (D r) ε P' →
        HasScalarCharacter P'.obj.representation (Subgroup.center (Gₕ r).Extension).subtype χ →
        IsKPCharacterLift hn (Kₕ r) H c (D r) ε P'.obj.representation ρ → Nonempty (P ≅ P') := by
  let := (D r).topology
  let := (D r).isTopologicalGroup
  intro hl
  obtain ⟨χ,hχ⟩ := exists_centralCharacter_of_irreducible_localCover (Gₕ r) (D r) P.obj hP.1
  have hiP := hP.1
  let : Nontrivial P.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (Gₕ r).Extension)
    P.obj.representation.asModule
  have hg (a) : χ ⟨inl (Gₕ r) a, (Gₕ r).inl_mem_center a⟩ = ε.val a := by
    obtain ⟨v,hv⟩ := exists_ne (0 : P.obj)
    exact Units.ext (smul_left_injective ℂ hv ((hχ _ v).symm.trans (P.property a v)))
  have hd := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ r
  let ω' := kpScalarPowerCharacter (Gₕ r) hA hd χ
  obtain ⟨W, hW, hM, π, ⟨-,hs',hω'⟩,hl',-⟩ := (hm F n hζ hn hA H hH r hr c (hc r) (ψ r)
    (hψ r) (D r) ε ω' χ hg (fun _ => rfl)).2 P ⟨hiP,hP.2,hχ⟩
  obtain ⟨e⟩ := hu F n hζ hn hA H hH r hr c (hc r) (ψ r) (hψ r) (D r) ε P P
    (isKPWeaklyEquivalent_of_iso _ _ _ _ n hn ε (Iso.refl P)) W π V ρ ω' ω hs' hω'
    (kpScalarPowerCharacter_roots (Gₕ r) hA hd χ) hs hω ht hl' hl
  have he : ω' = ω := kp_scalarCharacter_unique hi (meticScalar_of_equiv e hω') hω
  have hp (x : Fˣ) : χ ⟨_, scalarPowerLift_mem_center (Gₕ r) n hA x⟩ = ω x := DFunLike.congr_fun he x
  refine ⟨χ,hg,hp,hχ,?_⟩
  obtain ⟨L, -, -, huniq⟩ := (hm F n hζ hn hA H hH r hr c (hc r) (ψ r) (hψ r)
    (D r) ε ω χ hg hp).1 V ρ ⟨hi,hs,hω⟩
  intro P' hP' hχ' hL'
  obtain ⟨i⟩ := huniq P ⟨hiP,hP.2,hχ⟩ hl
  obtain ⟨j⟩ := huniq P' ⟨hP'.1,hP'.2,hχ'⟩ hL'
  exact ⟨i.symm ≪≫ j⟩

end Hilbert
end Langlands.KazhdanPatterson
