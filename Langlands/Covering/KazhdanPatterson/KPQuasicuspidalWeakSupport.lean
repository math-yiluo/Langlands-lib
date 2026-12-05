import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupport
import Langlands.Covering.KazhdanPatterson.KPOneBlockProductProof
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductCuspidality
import Langlands.Covering.KazhdanPatterson.KPLeviQuasicuspidalOfStandard

/-! # The weak cuspidal support of a quasicuspidal representation

A metaplectic tensor product of quasicuspidal representations is quasicuspidal on the covered
Levi of its block shape (`isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct`). For an
irreducible quasicuspidal genuine representation `ρ` of the cover of `GL_d(F)` with central
character `ω`, the Jacquet module of `ρ` along the one-block shape `(d)`
(`kpOneBlockJacquet`) is a quasicuspidal metaplectic tensor product of the one-term family
`(ρ)` whose normalized induction is `ρ` (`IsKPQuasicuspidal.oneBlockDatum`); hence `[ρ]` is a
weak cuspidal support of `ρ` (`IsKPQuasicuspidal.isKPWeakCuspidalSupport_singleton`). -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open CuspidalSupport.LeviAdmissibility (oneBlock)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- A metaplectic tensor product `(π₁ ⊗ ⋯ ⊗ πₖ)_ω` of quasicuspidal genuine representations
along a block shape `B` is quasicuspidal on the covered Levi of `B`: its Jacquet modules along
the proper refinements of `B` vanish. -/
theorem isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (B : BlockShape r) (hB : 0 < B.length)
    (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
    (π : ∀ i : Fin B.length, letI := (Dᵢ i).topology;
      GenuineSmoothRep.{u, u, u} (inl (twistedBlockCocycle B κ H c i)) ε)
    (hπ : ∀ i, letI := (Dᵢ i).topology;
      IsKPQuasicuspidal (twistedBlockCocycle B κ H c i) (Dᵢ i) hn (π i).obj.representation)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hA Dᵢ hB π ω τ) :
    letI := D.topology
    IsKPLeviQuasicuspidal σ D hn B τ.obj.representation := by
  obtain ⟨I, hI⟩ : ∃ I, kpRootShape r I = B :=
    ⟨_, kpRootShape_leviRootSubsetEquiv r B⟩
  subst hI
  exact isKPLeviQuasicuspidal_of_isKPStandardCuspidal_shape σ D hn I rfl τ.obj
    (isKPStandardCuspidal_of_isGenuineMetaplecticTensorProduct σ D hn ε I hB κ H c m hA Dᵢ π hπ
      ω τ hτ)

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- The normalized Jacquet module of a genuine representation `ρ` of the cover of `GL_d(F)` along
the one-block shape `(d)`: the representation of the covered Levi of `(d)` corresponding to
`ρ`. -/
def kpOneBlockJacquet (hn : (n : F) ≠ 0)
    (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) {d : ℕ} (hd : 0 < d)
    (ρ : KPGenuineSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε) :
    KPGenuineLeviSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε
      (oneBlock d hd) :=
  (kpNormalizedJacquet ((K d).pointwiseMul (determinantTwist H c)) (D d) hn ε
    (oneBlock d hd)).obj ρ

/-- The one-block cuspidal datum of an irreducible quasicuspidal genuine representation `ρ` of
the cover of `GL_d(F)` with central character `ω`: the normalized Jacquet module
`J = kpOneBlockJacquet hn K H c D ε hd ρ` of `ρ` along the one-block shape `(d)` is a metaplectic
tensor product of the one-term family `(ρ)` for `ω` (with the comparison
`oneBlockTrivialMapData`), it is quasicuspidal on the covered Levi of `(d)`, and `ρ` is a
subrepresentation of the normalized induction of `J`. -/
theorem IsKPQuasicuspidal.oneBlockDatum {d : ℕ} (hd : 0 < d)
    {ρ : KPGenuineSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε}
    (hρ : letI := (D d).topology; ρ.obj.IsIrreducible)
    (hcusp : letI := (D d).topology
      IsKPQuasicuspidal ((K d).pointwiseMul (determinantTwist H c)) (D d) hn
        ρ.obj.representation)
    (ω : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (hω : letI := (D d).topology
      ∀ (z : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension) (v : ρ.obj),
        ρ.obj.representation (z : ((K d).pointwiseMul (determinantTwist H c)).Extension) v =
          (ω z : ℂ) • v) :
    IsGenuineMetaplecticTensorProduct (oneBlock d hd) n
        ((K d).pointwiseMul (determinantTwist H c)) hn (D d) ε
        (fun i => K ((oneBlock d hd).size i)) H c (oneBlockTrivialMapData hd (K d) H c) hA
        (fun i => D ((oneBlock d hd).size i)) Nat.one_pos (fun _ => ρ) ω
        (kpOneBlockJacquet hn K H c D ε hd ρ) ∧
      (letI := (D d).topology;
        IsKPLeviQuasicuspidal ((K d).pointwiseMul (determinantTwist H c)) (D d) hn
          (oneBlock d hd)
          (kpOneBlockJacquet hn K H c D ε hd ρ).obj.representation) ∧
      (letI := (D d).topology;
        ρ.obj.IsSubrepresentation
          ((kpNormalizedInduction ((K d).pointwiseMul (determinantTwist H c)) (D d) hn ε
            (oneBlock d hd)).obj
            (kpOneBlockJacquet hn K H c D ε hd ρ)).obj) := by
  have hJ := isGenuineMetaplecticTensorProduct_of_eq_oneBlockShape K hn H c ε D hA hd
    (oneBlock d hd) rfl (oneBlockTrivialMapData hd (K d) H c) (fun _ => rfl) Nat.one_pos
    (fun _ => ρ) ρ HEq.rfl hρ ω hω
  refine ⟨hJ, ?_, ?_⟩
  · exact isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct _ (D d) hn ε
      (oneBlock d hd) Nat.one_pos (fun i => K ((oneBlock d hd).size i)) H c
      (oneBlockTrivialMapData hd (K d) H c) hA (fun i => D ((oneBlock d hd).size i))
      (fun _ => ρ) (fun _ => hcusp) ω _ hJ
  · let := (D d).topology
    let e := (ObjectProperty.ι _).mapIso
      (oneBlockInductionJacquetIso hd (K d) hn H c (D d) ε ρ).symm
    exact ⟨e.hom, SmoothRep.hom_hom_injective e⟩

/-- The weak equivalence class `[ρ]` alone is a weak cuspidal support of an irreducible
quasicuspidal genuine representation `ρ` with a central character. -/
theorem IsKPQuasicuspidal.isKPWeakCuspidalSupport_singleton {d : ℕ} (hd : 0 < d)
    {ρ : KPGenuineSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε}
    (hρ : letI := (D d).topology; ρ.obj.IsIrreducible)
    (hcusp : letI := (D d).topology
      IsKPQuasicuspidal ((K d).pointwiseMul (determinantTwist H c)) (D d) hn
        ρ.obj.representation)
    (ω : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (hω : letI := (D d).topology
      ∀ (z : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension) (v : ρ.obj),
        ρ.obj.representation (z : ((K d).pointwiseMul (determinantTwist H c)).Extension) v =
          (ω z : ℂ) • v) :
    IsKPWeakCuspidalSupport hn hA K H c D ε ρ {kpWeakClassOf hn K H c D ε ρ hρ} := by
  obtain ⟨hJ, hq, hsub⟩ := IsKPQuasicuspidal.oneBlockDatum (hA := hA) hd hρ hcusp ω hω
  exact ⟨oneBlock d hd, Nat.one_pos, oneBlockTrivialMapData hd (K d) H c, ω, fun _ => ρ,
    fun _ => hρ, _, hJ, hq, hsub, rfl⟩

end Family

end Langlands.KazhdanPatterson
