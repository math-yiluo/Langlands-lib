import Langlands.Endoscopy.Tempered.ResidualAssemblyStatement
import Langlands.Endoscopy.Tempered.ResidualDescentProof
import Langlands.Endoscopy.Tempered.OuterGenericFiberProof

/-! # The positive-degree residual factor from a full packet

The second alternative of `IsResidualSlot` is assembled from the descent of the paired action
to the connected models (`ResidualDescentStatement`), whose weights are the occurrence counts
of the tags divided by the component index, and in the outer case from the count of generic
full occurrences (`OuterGenericFiberStatement`). -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet Whittaker MeasureTheory HarmonicAnalysis

universe u v w i g r o a j t m y

attribute [local instance] ResidualRestriction.add ResidualRestriction.mod

/-- A coset test takes the value of the zero extension at the translated point. -/
theorem cosetTest_val {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (H : Subgroup G) (hH : IsOpen (H : Set G)) (r : G) (f : SchwartzBruhat H)
    (y : G) : cosetTest H hH r f y = SchwartzBruhat.extendZero hH f (r⁻¹ * y) := rfl

/-- `ResidualDescentStatement` and `OuterGenericFiberStatement` imply
`ResidualAssemblyStatement`. The involution `θ` of the residual group is `η` transported
through `β`; the descent along a section of the tags gives the extensions, the restriction
datum and the weights; each residual test matches through its coset test; and the outer
alternative takes its two generic occurrences from `OuterGenericFiberStatement`. -/
theorem residualAssembly_of_descent
    (hdesc : ResidualDescentStatement.{u,v,w,i,g,r,o,j,t})
    (hfib : OuterGenericFiberStatement.{u,v,w,i,g,r,o,a,j,t}) :
    ResidualAssemblyStatement.{u,v,w,i,g,r,o,a,j,t,m,y} := by
  intro W _ _ K B D G M allowed hECR x hxG hdeg htemp hpaired hA hmf hinj s ε hcomp hmatch
    _ _ _ ν _ hν U χ houter hadm S J _ _ V _ _ ρ tag label hρadm hsurj hequiv hlabel hstrong
    H _ _ _ μ η N ψ β axis hμ hβη hβaxis hψ X _ _ π hπ
  -- The involution of the residual group transported from `η` through `β`.
  let θ : residualGroup B x ≃* residualGroup B x :=
    (β.toMulEquiv.symm.trans η).trans β.toMulEquiv
  have hθ : ∀ h : H, β (η h) = θ (β h) := by
    intro h
    change β (η h) = β (η (β.symm (β h)))
    rw [ContinuousMulEquiv.symm_apply_apply]
  have hθact : ∀ g : residualGroup B x, (θ g : (B.group x).X) = ε * g * ε⁻¹ := by
    intro g
    have h1 := hβη (β.symm g)
    rw [ContinuousMulEquiv.apply_symm_apply] at h1
    exact h1
  -- A section of the tags.
  choose pickB pickK hpick using hsurj
  obtain ⟨p, T, R, hRtag, hRid, hweight, -⟩ := hdesc B x hpaired
    (fun a b hab => by rw [hmf hab]) s ε θ hcomp hθact hadm S ρ tag
    (fun d => ⟨pickB d, pickK d⟩) hequiv hpick
  refine Or.inr ⟨x, s, ε, inferInstance, inferInstance, inferInstance, ν, inferInstance, β, V,
    inferInstance, inferInstance, ρ, p, θ, T, R, U, χ, axis, hxG, hdeg, htemp, hA, hν, hμ, hθ,
    hβaxis, hψ, fun d => ⟨hρadm d, hπ d⟩, fun d => (hweight d).symm, ?_, fun f z => Iff.rfl,
    ?_, ?_⟩
  · -- Every test on the residual group has a residual match: one translated test.
    intro f
    have hsupp : B.S.Support (B.P x) s
        (cosetTest (residualGroup B x) (B.group x).identity.isOpen ε f) := by
      intro hkind
      rcases hcomp with ⟨hk, -⟩ | ⟨-, -, -, -, -, e, -, he, -, hεe⟩
      · exact absurd hkind hk
      refine ⟨fun hs y hy => ?_, fun hs y hy => ?_⟩
      · rw [ite_eq_left hs] at hεe
        change cosetTest (residualGroup B x) (B.group x).identity.isOpen ε f y = 0
        rw [cosetTest_val, hεe, inv_one, one_mul]
        exact SchwartzBruhat.extendZero_apply_of_not_mem _ f hy
      · rw [ite_eq_right hs] at hεe
        change cosetTest (residualGroup B x) (B.group x).identity.isOpen ε f y = 0
        rw [cosetTest_val, hεe]
        apply SchwartzBruhat.extendZero_apply_of_not_mem
        intro hmem
        have h1 : e⁻¹ * y ∈ (B.group x).identity := hmem
        have h2 : (e⁻¹ * y) * y⁻¹ ∈ (B.group x).identity := mul_mem h1 (inv_mem hy)
        rw [mul_inv_cancel_right] at h2
        exact he (by simpa using inv_mem h2)
    obtain ⟨n, y, hn, hy⟩ := hmatch _ hsupp
    refine ⟨∑ l, (D.E x s).value (y l), ?_⟩
    unfold ResidualMatch
    exact ⟨1, fun _ => 1, fun _ => cosetTest (residualGroup B x) (B.group x).identity.isOpen ε f,
      fun _ => n, fun _ => y, fun _ => ⟨hn, hsupp, hy⟩, by simp only [Fin.sum_univ_one, one_smul],
      by simp only [Fin.sum_univ_one, one_mul]⟩
  · -- Every tag is realized by a summand on which projection after inclusion is the identity.
    intro d
    obtain ⟨e, he⟩ := hRtag (pickB d)
    refine ⟨pickB d, e.symm (pickK d), ?_, hRid _ _⟩
    rw [he, Equiv.apply_symm_apply, hpick]
  · by_cases hε1 : ε = 1
    · -- The identity component: the connected labels at `s`.
      left
      refine ⟨hε1, ⟨s, ?_⟩, label, rfl, hstrong, ?_⟩
      · intro hkind
        rcases hcomp with ⟨hk, -⟩ | ⟨-, -, -, -, -, e, -, he, -, hεe⟩
        · exact absurd hkind hk
        by_contra hs
        rw [ite_eq_right hs] at hεe
        rw [← hεe, hε1] at he
        exact he (one_mem _)
      · intro b k d hd
        obtain ⟨e, he⟩ := hRtag b
        rw [he] at hd
        cases Option.some.inj hd
        exact hlabel b (e k) _
    · -- The outer component: detection and the two generic occurrences.
      right
      rcases hcomp with ⟨-, hε⟩ | ⟨hkind, -, -, -, -, e, -, he, he2, hεe⟩
      · exact absurd hε hε1
      have hs : s ∉ (B.P x).family.plus := fun hs => hε1 (by rw [hεe, ite_eq_left hs])
      rw [ite_eq_right hs] at hεe
      rw [← hεe] at he he2
      obtain ⟨L, ξ, h, hsurjh, hh, hξ, hdet⟩ := houter hε1
      have hgen := hfib B D G M hECR x hxG hdeg htemp hkind hpaired hA hinj s ε hs he he2 L ξ U χ
        h hsurjh hh hξ hdet S ρ tag label hequiv hlabel hstrong
      exact ⟨hkind, hpaired, hs, he, he2, L, ξ, h, hh, hξ, hdet, hgen.2.1⟩

/-- `Langlands.Endoscopy.Tempered.ResidualAssemblyStatement` holds in all its universes: from a
multiplicity-free full packet with signs and splittings of its restrictions, the transported
data form a residual slot with the prescribed occurrence-count coefficients and the pulled-back
`ResidualMatch`. -/
theorem residualAssembly : ResidualAssemblyStatement.{u,v,w,i,g,r,o,a,j,t,m,y} :=
  residualAssembly_of_descent residualDescent.{u,v,w,i,g,r,o,j,t}
    outerGenericFiber.{u,v,w,i,g,r,o,a,j,t}

end Langlands.Endoscopy.Tempered
