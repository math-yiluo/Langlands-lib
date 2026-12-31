import Langlands.Endoscopy.TwistedTransferFactor.GlobalZPairLift.Idele
import Langlands.Endoscopy.TwistedTransferFactor.GlobalZPairLift.Linearization
import Langlands.Endoscopy.TwistedTransferFactor.GlobalZPairLift.Pairing

/-! # Exact cocycle lifting at a finite Galois layer -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor.GlobalLift

open Langlands.Global CentreLattice InducedCentre NormalizedTwoCocycle SplittingModule
open ClassFieldTheory.Global

set_option backward.isDefEq.respectTransparency false
attribute [local instance] evaluationTopology points_group

variable {Γ M : Type} [Group Γ] [Fintype Γ] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [MulDistribMulAction Γ (Points M)]

set_option maxHeartbeats 900000 in
/-- For a class extension with cohomologically trivial splitting module the
lifting can be done with trivial correction in the quotient. -/
theorem extension_lift (E : Type) [Field E] [NumberField E]
    {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    [MulDistribMulAction G (IdeleClasses E)] [ContinuousSMul G (IdeleClasses E)]
    (c : NormalizedTwoCocycle G (IdeleClasses E)) (q : G →* Γ)
    (hB : Tate.IsCohomologicallyTrivial (splitting c))
    (ha : ∀ γ : Γ, ∃ a : M ≃+ M, ∀ x : Points M,
      γ • x = x.comp a.toAddMonoidHom.toMultiplicative) :
    HasLift (q.comp (Extension.projection c)) (Points M) := by
  classical
  let : TopologicalSpace (SplittingModule.Ideal G) := ⊥
  have : DiscreteTopology (SplittingModule.Ideal G) := ⟨rfl⟩
  have : T2Space (Additive (IdeleClasses E)) := Rigid.Global.LevelFirst.t2_ideleClasses E
  let B := splitting c
  let : TopologicalSpace B := (inferInstance :
    TopologicalSpace (Additive (IdeleClasses E) × SplittingModule.Ideal G))
  have : IsTopologicalAddGroup B := (inferInstance :
    IsTopologicalAddGroup (Additive (IdeleClasses E) × SplittingModule.Ideal G))
  have : T2Space B := (inferInstance :
    T2Space (Additive (IdeleClasses E) × SplittingModule.Ideal G))
  let d : B →+ SplittingModule.Ideal G := AddMonoidHom.snd _ _
  have hd : Factors d := by
    intro ι _ P hp hcl n hn hP hU f hf hfP
    refine idele_factor (ι := ι) (I := SplittingModule.Ideal G) E P hp hcl n hn hP ?_ f hf hfP
    intro x hx
    exact funext (hU x (fun i => congrFun hx i))
  have hc (g : G) : Continuous (B.ρ g) := by
    have ht : Continuous (fun i : SplittingModule.Ideal G => SplittingModule.twist c g i.val) :=
      continuous_of_discreteTopology
    have hu : Continuous (coefficientAction (A := IdeleClasses E) g) :=
      (show Continuous (fun a : IdeleClasses E => g • a) from continuous_const_smul g)
    have hi : Continuous (fun i : SplittingModule.Ideal G =>
        (show SplittingModule.Ideal G from (ideal G).ρ g i)) :=
      continuous_of_discreteTopology
    exact ((hu.comp continuous_fst).add (ht.comp continuous_snd)).prodMk
      (hi.comp continuous_snd)
  have hu (g : G) (b : B) (hb : d b = 0) : d (B.ρ g b) = 0 := by
    change (ideal G).ρ g (d b) = 0
    rw [hb, map_zero]
  let := quotientAction q (Points M)
  let := translation (q.comp (Extension.projection c)) (Points M)
  let := quotientAction (q.comp (Extension.projection c)) (Points M)
  intro f hf hz
  have : IsTopologicalGroup (Points M) := points_group M
  obtain ⟨l, hl, he⟩ := linearize (Q := InducedCentre.normalized (Points M) Γ) c f
    (fun x y => hz x y)
  have hcl : Continuous l := continuous_linearized
    (P := Additive (InducedCentre.normalized (Points M) Γ)) c l (by
    change Continuous (l ∘ symbol c)
    rw [show l ∘ symbol c = fun x => Additive.ofMul (f x) from funext hl]
    exact hf)
  obtain ⟨u, huc, hue, hup⟩ := lift_equivariant B q ha d hd hc hu hB l hcl he
  refine ⟨fun x => (u (symbol c x)).toMul, 1, huc.comp (continuous_universal c), ?_, ?_⟩
  · intro x y
    have hxy : u (symbol c (x * y)) =
        u (B.ρ x.right (symbol c y)) + u (symbol c x) :=
      (congrArg u (universal_mul c x y)).trans (map_add u _ _)
    refine (congrArg Additive.toMul hxy).trans ?_
    funext a
    exact congrArg (· * (u (symbol c x)).toMul a) (hue x.right (symbol c y) a)
  · intro x
    rw [smul_one, div_one, mul_one, hup]
    exact (congrArg Additive.toMul (hl x)).symm

attribute [local instance] relativeIdeleClassAction relativeGaloisTopology

/-- Apply the extension calculation to the actual arithmetic relative Weil group. -/
theorem relative_lift (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] (c : FundamentalClass.ClassFamily.{0})
    (hgen : FundamentalClass.Generates c) (hres : FundamentalClass.Restriction c)
    (q : (E ≃ₐ[F] E) →* Γ)
    (ha : ∀ γ : Γ, ∃ a : M ≃+ M, ∀ x : Points M,
      γ • x = x.comp a.toAddMonoidHom.toMultiplicative) :
    HasLift (q.comp (RelativeWeilGroup.projection c F E)) (Points M) := by
  let := Fintype.ofFinite (E ≃ₐ[F] E)
  exact extension_lift E (ClassExtension.representative (c F E)) q
    (global_trivial F E c hgen hres) ha

end Langlands.Endoscopy.TwistedTransferFactor.GlobalLift
