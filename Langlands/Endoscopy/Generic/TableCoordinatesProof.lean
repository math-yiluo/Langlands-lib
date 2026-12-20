import Langlands.Endoscopy.Generic.TableCoordinates
import Langlands.Endoscopy.Generic.TableRestrictionProof
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis Tempered ClassicalPacket
open scoped Classical

universe u v w i g r o j b h z e

private theorem extendCharacter {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module (ZMod 2) B] (q : A →+ B) (hq : Function.Injective q) (χ : AddChar A ℂ) :
    ∃ ψ : AddChar B ℂ, ∀ y, ψ (q y) = χ y := by
  let := AddCommGroup.zmodModule (n := 2) (fun x : A => by
    apply hq
    rw [map_nsmul, map_zero, two_nsmul, ← two_smul (R := ZMod 2),
      show (2 : ZMod 2) = 0 by decide, zero_smul])
  obtain ⟨p, hp⟩ := (q.toZModLinearMap 2).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hq)
  exact ⟨χ.compAddMonoidHom p.toAddMonoidHom, fun y => congrArg χ (LinearMap.congr_fun hp y)⟩

private theorem eqOfCharacter {S : Type b} [Group S] [Fintype S]
    {U V : Type e} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ S U) (σ : Representation ℂ S V)
    [ρ.IsIrreducible] [σ.IsIrreducible] (h : ∀ x, ρ.character x = σ.character x) :
    Nonempty (ρ.Equiv σ) := by
  have hn : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hn
  have ha := Representation.char_orthonormal σ ρ
  have he : Nonempty (σ.Equiv σ) := ⟨Representation.Equiv.refl σ⟩
  by_contra hne
  simp only [h, Representation.char_orthonormal, ite_eq_left he, ite_eq_right hne] at ha
  norm_num at ha

private theorem averageFixed {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] (β : G ≃ₜ* H) (c : G ≃ₜ* G) (hc : Function.Involutive c)
    (f : SchwartzBruhat G) :
    outerAverage ((β.symm.trans c).trans β)
        (Hecke.TestFunction.pullback β.symm.toHomeomorph (outerAverage c f)) =
      Hecke.TestFunction.pullback β.symm.toHomeomorph (outerAverage c f) := by
  ext y
  change (2 : ℂ)⁻¹ * (outerAverage c f (β.symm y) +
    outerAverage c f (β.symm (β (c.symm (β.symm y))))) = outerAverage c f (β.symm y)
  rw [β.symm_apply_apply]
  have hcc (x : G) : c.symm (c.symm x) = x := by
    apply c.injective
    rw [c.apply_symm_apply]
    apply c.injective
    rw [c.apply_symm_apply, hc x]
  change (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * (f _ + f (c.symm (β.symm y))) +
    (2 : ℂ)⁻¹ * (f (c.symm (β.symm y)) + f (c.symm (c.symm (β.symm y))))) =
      (2 : ℂ)⁻¹ * (f (β.symm y) + f (c.symm (β.symm y)))
  rw [hcc]
  ring

/-- Surjectivity of connected labels and the averaged trace coordinates at a fixed normalization. -/
theorem tableCoordinates :
    TableCoordinatesStatement.{u,v,w,i,g,r,o,j,b,h,z,e} := by
  intro F _ _ _ _ _ W _ _ K B x X w' hs
  have onto : Function.Surjective (X.labels w').ρ := by
    intro a
    obtain ⟨ψ, hψ⟩ := extendCharacter _ (X.labels w').presents.1 ((X.labels w').η a)
    obtain ⟨d, hd⟩ := hs ψ
    refine ⟨d, (X.d w').distinct _ _ (eqOfCharacter _ _ ?_)⟩
    intro s
    obtain ⟨y, rfl⟩ := (X.equiv w').surjective s
    refine (X.trace w' _ y.toAdd).trans (Eq.trans ?_ (X.trace w' a y.toAdd).symm)
    rw [← (X.labels w').pairing, hd, hψ]
  refine ⟨onto, ?_⟩
  intro β hm c hc hbranch
  have read (f : SchwartzBruhat X.G) :
      (X.labels w').Reads (tableConnectedTest B x β (outerAverage c f)) (X.θ (outerAverage c f)) := by
    let R := X.full w'
    let B' : PacketTable.{u,v,w,i,g,r,o} K := { B with packet := Function.update B.packet x R }
    have eq : B'.packet x = R := Function.update_self x _ _
    let run (P : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x)) : Prop :=
      ∀ res : P.Occ → X.Q.I, Function.Surjective res →
      (∀ a, TableBranching (B.group x) (B.C.kind (B.P x).group)
        (fun d : {d : P.Occ // res d = a} => P.label d.val)
        ((X.Q.π a).comp β.symm.toMonoidHom) (X.μ.map β)
        (Hecke.TestFunction.pullback β.symm.toHomeomorph (outerAverage c f))) →
      RestrictsAt P res (tableConnectedTest B x β (outerAverage c f)) (X.θ (outerAverage c f))
    have hr : run R := by
      rw [← eq]
      exact fun res h => tableRestriction.{u,v,w,i,g,r,o,h,j,z} B' x X.μ β hm res h
        X.Q.π X.Q.adm X.Q.irr (outerAverage c f)
    apply hr _ onto
    intro a
    refine ⟨(hbranch a).1, fun hk => ?_⟩
    obtain ⟨ε, hε, hε', cover, act, mp, inj, occurs, twist⟩ := (hbranch a).2 hk
    exact ⟨ε, _, hε, hε', cover, act, mp, inj, occurs, twist, .inl (averageFixed β c hc f)⟩
  refine ⟨⟨β.toEquiv, tableConnectedTest B x β, ?_, c, hc, read⟩, rfl, rfl, rfl⟩
  intro f y
  exact (SchwartzBruhat.extendZero_apply_subtype (B.group x).identity.isOpen
    (Hecke.TestFunction.pullback β.symm.toHomeomorph f) (β y)).trans (congrArg f (β.symm_apply_apply y))

end Langlands.Endoscopy.Generic
