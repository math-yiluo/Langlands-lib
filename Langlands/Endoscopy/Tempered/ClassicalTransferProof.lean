import Langlands.Endoscopy.Tempered.ClassicalTransferStatement
import Langlands.Endoscopy.Tempered.ConnectedRemovalProof
import Langlands.Endoscopy.Tempered.LeviProductTransferProof
import Langlands.Endoscopy.Tempered.ResidualSlotProof
import Langlands.Endoscopy.Tempered.ClassicalGenericActionProof
import Langlands.Endoscopy.Classification.StandardDescentProof
import Langlands.Endoscopy.Tempered.ResidualGenericOrbitsProof
import Langlands.Endoscopy.Tempered.ConnectedResidualSlotProof
import Langlands.Endoscopy.Tempered.ResidualAssemblyProof
import Langlands.Endoscopy.Tempered.GLCycleSourceProof
import Langlands.Endoscopy.Tempered.CycleFactorTransferProof
import Langlands.Endoscopy.Tempered.ResidualFactorTransferProof
import Langlands.Endoscopy.Tempered.LeviGenericMemberProof
import Langlands.Endoscopy.Tempered.ClassicalClassesProof

/-! # The generic summand for a positive-degree residual group

`classicalTransfer` proves `ClassicalTransferStatement`. Each linear block is normalized
by `hasCycleBlock_glCycle`, the residual factor by `connectedResidualSlot` on the
identity component and by `residualAssembly` with `residualSlot` on an outer component,
and the occurrence sum is regrouped by connected class with `sum_fixed_tags`.
`leviProductTransfer` turns the defining identity into the product form used by
`classicalGenericAction_of_residual`, and `genericCoefficient` gives the scalar on the
selected family. -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Generic
universe u v w i g r o a j t m y l e d h b x s k
open Packet
universe d₀ d₁ a₁ l₁ e₁ k₁ v₁ p j₀

section
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a})
    {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1)
    {ι : Type b} [Fintype ι] [DecidableEq ι]
    {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    {Z : ι → Type e₁} [∀ i, Group (Z i)] [∀ i, TopologicalSpace (Z i)]
    [∀ i, IsTopologicalGroup (Z i)] [∀ i, SecondCountableTopology (Z i)]
    [∀ i, MeasurableSpace (Z i)] [∀ i, BorelSpace (Z i)]
    {Γ : ι → Type a₁} {μ : ∀ i, Measure (H i)} {κ : ∀ i, Measure (Z i)}
    (θ : ∀ i, H i ≃* H i)
    (O : LeviOrbitFamily.{b,m,d₁,a₁} Γ μ (fun i => (θ i).toMonoidHom))
    (L : LeviOrbitFamily.{b,e₁,l₁,a₁} Γ κ (fun i => MonoidHom.id (Z i)))
    (j : ι) (n len : ℕ) (t : ZMod 2) (N : Subgroup (H j)) (ψ : N →* ℂˣ)
    {X : Type y} [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ (H j) X)
    (Match : SchwartzBruhat (H j) → ℂ → Prop) (S : SchwartzBruhat (Z j) →ₗ[ℂ] ℂ)

set_option maxHeartbeats 3000000 in
/-- The normalized data of one linear block: the cycle structure of `IsGLCycle`, a
one-dimensional Whittaker space, and matching tests with the prescribed value of the
endoscopic distribution. -/
theorem hasCycleBlock_glCycle (src : GLCycleSourceStatement.{u,v,w,i,g,r,o,a,e,l,d,d₀,y})
    (member : LeviGenericMemberStatement.{e,d,y,h,m,b,j₀,x,g,r,i,i})
    (transfer : CycleFactorTransferStatement.{b,m,d₁,a₁,l₁,e₁,e})
    {G₀ : Index (Quadratic W)} (M : G₀.ProperLevi)
    (ih : ∀ y : Key K, y.G.Smaller G₀ → y.G.Tempered y.ψ → D.ECR1 y)
    (hn : n ∈ M.blocks) (hc : Continuous (θ j))
    (data : HasCycleBlock.{u,v,w,i,g,r,o,a,l,e,d,m,y,b,d₀,d₁,a₁,l₁,e₁}
      D σ hσ θ O L j n len t N ψ ρ Match S) :
    IsGLCycle.{l,e,m,d,y} σ hσ n len t (μ j) (θ j) N ψ ρ Match ∧
    Module.finrank ℂ (functionals N ψ ρ) = 1 ∧
    ∀ f z, Match f z → ∃ h, (∀ γ, O.factorSum j γ f = L.factorSum j γ h) ∧ S h = z := by
  obtain ⟨_, _, _, ms₀, bs₀, ν, _, V, _, _, π, ha, U, χ, ω, Single, α, axis,
    hω, hspan, hsrc, hpow, haxis, hψ, hsub, hm, hs⟩ := data
  let τ : Representation ℂ (Fin (len + 1) → GeneralLinear n E) X := ρ.comp α.symm.toMonoidHom
  let η := (α.symm.toMulEquiv.trans (θ j)).trans α.toMulEquiv
  let δ := cycleTwist σ hσ n t
  have hs' := hs
  obtain ⟨shift, wrap, _, _, hμ, _⟩ := hs'
  have rot : ∀ x k, η x k = if k = Fin.last len then δ (x (finRotate (len + 1) k))
      else x (finRotate (len + 1) k) := by
    intro x k
    change α (θ j (α.symm x)) k = cycleShift δ.toMonoidHom len x k
    induction k using Fin.lastCases with
    | last =>
      rw [cycleShift_last]
      have h := wrap (α.symm x)
      rw [α.apply_symm_apply] at h
      exact h
    | cast k =>
      rw [cycleShift_castSucc]
      have h := shift (α.symm x) k
      rw [α.apply_symm_apply] at h
      exact h
  have hδ : Continuous δ.toMonoidHom := by
    have hd : Continuous (fun a : GeneralLinear n E => fun _ : Fin (len + 1) => a) :=
      continuous_pi fun _ => continuous_id
    apply ((continuous_apply (Fin.last len)).comp (α.continuous.comp
      (hc.comp (α.symm.continuous.comp hd)))).congr
    intro x
    change η (fun _ => x) (Fin.last len) = δ x
    rw [rot, ite_eq_left rfl]
  have hdim := member.1 U χ π ω hω hspan len τ hpow
  have hEq : functionals N ψ ρ = functionals (cycleSubgroup U len) (cycleCharacter U len χ) τ := by
    ext ℓ
    constructor
    · intro h k z
      have he := h (axis k) z
      rw [hψ, show (axis k : H j) = α.symm k from (α.eq_symm_apply).mpr (haxis k)] at he
      exact he
    · intro h k z
      let u : cycleSubgroup U len := ⟨α k, hsub k⟩
      have ha' : axis u = k := Subtype.ext (α.injective (haxis u))
      have he := h u z
      change ℓ (ρ (α.symm (α k)) z) = _ at he
      rw [α.symm_apply_apply, ← hψ, ha'] at he
      exact he
  refine ⟨?_, by rw [hEq]; exact hdim, fun f z hf => transfer O L j hc ν δ.toMonoidHom hδ
    len α Single S hs f z ((hm f z).mp hf)⟩
  obtain ⟨lc, td, sc, ms, bs, ν', haar, β, V', ac, mod', π', ha', T, U', χ', ω', axis', Single',
    hν', hη, ⟨e'⟩, haxis', hψ', hω', hspan', ht, hfix, htot, hval, hm'⟩ :=
    (src.2 B D _ M ih n hn σ hσ t ν π ha U χ ω Single hω hspan hsrc len η rot τ hpow).2
  refine ⟨lc, td, sc, ms, bs, ν', haar, α.trans β, V', ac, mod', π', ha', T, U', χ', ω',
    fun i => axis.comp (axis' i), Single', ?_, ?_, ?_, ?_, ?_, hω', hspan', ht, hfix,
    htot, hval, ?_⟩
  · have eq : ms = ms₀ := bs.measurable_eq.trans bs₀.measurable_eq.symm
    subst ms
    have hβ : MeasurePreserving β (Measure.pi (fun _ : Fin (len + 1) => ν))
        (Measure.pi (fun _ : Fin (len + 1) => ν')) := ⟨β.continuous.measurable, hν'⟩
    exact (hβ.comp hμ).map_eq
  · intro x k
    have he := hη (α x) k
    change β (α (θ j (α.symm (α x)))) k = _ at he
    rw [α.symm_apply_apply] at he
    exact he
  · refine ⟨Representation.Equiv.mk e'.toLinearEquiv (fun x => ?_)⟩
    have he := e'.isIntertwining' (α x)
    change e'.toLinearMap ∘ₗ ρ (α.symm (α x)) = _ at he
    rw [α.symm_apply_apply] at he
    exact he
  · intro i u
    change β (α (axis (axis' i u))) = _
    rw [haxis, haxis']
  · intro i u
    exact (hψ (axis' i u)).trans (hψ' i u)
  · intro f z
    exact (hm f z).trans (hm' _ z)

end

/-- Precomposition with an equivalence `π' ≃ π` identifies the `(U, χ)`-functionals of
`π` with those of `π'`. -/
private def pullFunctional {M : Type h} [Group M]
    {X : Type x} [AddCommGroup X] [Module ℂ X] {π π' : Representation ℂ M X}
    (U : Subgroup M) (χ : U →* ℂˣ) (A : π'.Equiv π) :
    functionals U χ π ≃ₗ[ℂ] functionals U χ π' where
  toFun ω := ⟨ω.val.comp A.toLinearMap, fun n v =>
    (congrArg ω.val (A.toIntertwiningMap.isIntertwining _ _ n.val v)).trans (ω.property n (A v))⟩
  invFun ω := ⟨ω.val.comp A.symm.toLinearMap, fun n v =>
    (congrArg ω.val (A.symm.toIntertwiningMap.isIntertwining _ _ n.val v)).trans (ω.property n (A.symm v))⟩
  left_inv ω := by
    apply Subtype.ext
    ext v
    exact congrArg ω.val (A.toLinearEquiv.apply_symm_apply v)
  right_inv ω := by
    apply Subtype.ext
    ext v
    exact congrArg ω.val (A.toLinearEquiv.symm_apply_apply v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxHeartbeats 6500000 in
/-- `ClassicalTransferStatement` from the seven statements it uses, taken as hypotheses. -/
theorem classicalTransfer_of_inputs
    (orbits : ResidualGenericOrbitsStatement.{u,v,w,i,g,r,o,j,t,p})
    (connected : ConnectedResidualSlotStatement.{u,v,w,i,g,r,o,a,j,t,m,y})
    (assemble : ResidualAssemblyStatement.{u,v,w,i,g,r,o,a,j,t,m,y})
    (src : GLCycleSourceStatement.{u,v,w,i,g,r,o,a,e,l,d,d₀,y})
    (transfer : CycleFactorTransferStatement.{b,m,d₁,a₁,l₁,e₁,e})
    (residual : ResidualFactorTransferStatement.{u,v,w,i,g,r,o,a,a₁,e₁})
    (member : LeviGenericMemberStatement.{e,d,y,h,m,b,j,x,g,r,i,i}) :
  ClassicalTransferStatement.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k,d₀,d₁,a₁,l₁,e₁,k₁,v₁,p} := by
  intro W _ _ K B D G₀ M allowed ih hecr htensor F _ E _ _ _ _ _ σ hσ G _ _ _ _ _ _ _ _ dg _
    P w _ _ _ _ ν _ ι _ _ r n len sign pos hpos H _ _ _ _ _ _ _ _ _ μ _ α θ hμ hθ hfin
    I _ L Wₘ J π hπ A V _ _ ρ e hρ hclasses U₀ χ₀ N ψ axis haxis hψ hsub
    x hx hxpos hxt hpair hsa hmf hinj s ε hcomp hex _ _ _ ν₀ _ hν₀ Uᵣ χᵣ hdet hadm Sᵣ Vᵣ _ _ ρᵣ
    tag label hr htag hequiv hlabel hcoset J' _ pick hpick hstrong hline β axisᵣ hβ hθᵣ
    haxisᵣ hχᵣ hsubᵣ hβeq Match hmres
    Z _ _ _ _ _ _ _ _ _ κ _ Γ O E₁ L₁ _ q R₀ _ _ τ ha hdata
    Eᵣ Lp Lm S₀ δ Fᵣ Gᵣ hmatchᵣ hsrc htgt hspec Defines hdef
    U χ C R Δ hp hd ho hker hu hχ hc hl hgeom hs hjac Y T Δ' hY
  let c := fun d : J => (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
    ∑ b, ∑ k : (Sᵣ b).I, if tag b k = d then (1 : ℂ) else 0
  have hdis : Pairwise fun a d => ¬ Nonempty ((FiniteTensor.external (ρ a)).Equiv
      (FiniteTensor.external (ρ d))) := by
    rintro a d hne ⟨p⟩
    apply hclasses (show a.val ≠ d.val from fun h => hne (Subtype.ext h))
    let p' : Representation.Equiv ((FiniteTensor.external (ρ a)).comp α.toMonoidHom)
        ((FiniteTensor.external (ρ d)).comp α.toMonoidHom) :=
      Representation.Equiv.mk p.toLinearEquiv fun m => p.isIntertwining' (α m)
    exact ⟨((e a).trans p').trans (e d).symm⟩
  have hcont : ∀ i, Continuous (θ i) := by
    intro i
    have ht := (continuous_apply i).comp (α.continuous.comp (w.levi.continuous.comp
      (α.symm.continuous.comp (continuous_mulSingle (A := H) i))))
    apply ht.congr
    intro a
    change α (w.levi (α.symm (Pi.mulSingle i a))) i = θ i a
    rw [hθ, α.apply_symm_apply, Pi.mulSingle_eq_same]
  have hn (i : ι) (hi : i ≠ r) : n i ∈ M.blocks := by
    rw [← show M.blocks.get (pos ⟨⟨i,hi⟩,0⟩) = n i from hpos ⟨i,hi⟩ 0]
    exact List.get_mem _ _
  have block (i : ι) (hi : i ≠ r) (a : J) :=
    hasCycleBlock_glCycle D σ hσ θ O E₁ i (n i) (len i) (sign i) (N i) (ψ i) (ρ a i)
      (Match i) _ src member transfer M ih (hn i hi) (hcont i) (hdata i hi a)
  have hlines := fun a i hi => (block i hi a).2.1
  have hgl := fun i hi a => (block i hi a).1
  have hmemb := member.2 r α.toMulEquiv U₀ χ₀ N ψ axis haxis hψ hsub π ρ
    (fun a => ⟨e a⟩) hlines β.toMulEquiv Uᵣ χᵣ axisᵣ haxisᵣ hχᵣ hsubᵣ ρᵣ hβeq
  obtain ⟨_, htrivial, hplus, houter⟩ := orbits B x hpair hmf s ε hcomp Uᵣ χᵣ hcoset
    Sᵣ ρᵣ tag label htag hequiv hlabel pick hpick hstrong
  have hlevi : SmoothStrong U₀ χ₀ (fun a => π (pick a)) (fun a => label (pick a)) := by
    obtain ⟨a, ha, hu, ht⟩ := hstrong
    exact ⟨a, (hmemb.1 (pick a)).some.toEquiv.nontrivial_congr.mpr ha,
      fun b hb => hu b ((hmemb.1 (pick b)).some.toEquiv.nontrivial_congr.mp hb), ht⟩
  obtain ⟨a₀, h₀, huniq, htriv⟩ := hlevi
  have : Nonempty J := ⟨pick a₀⟩
  have hm (a : J) (ha : Nontrivial (functionals U₀ χ₀ (π a))) :
      Module.finrank ℂ (functionals U₀ χ₀ (π a)) = 1 := by
    let ξ := (hmemb.1 a).some
    exact ξ.finrank_eq.trans (hline a (ξ.toEquiv.nontrivial_congr.mp ha))
  have hres : (∀ f, ∃ z, Match r f z) ∧ (∀ a, c a ≠ 0) ∧
      ∃ (p : J → ℂˣ) (T : ∀ a, Extension (θ r) (ρ a r)),
      (∀ f z, Match r f z → ∑ a, c a * (p a : ℂ) *
        twistedDistribution (μ r) (ρ a r) (hρ a r).1 (T a).toLinearMap f = z) ∧
      ∀ a (ℓ : functionals (N r) (ψ r) (ρ a r)),
        ℓ.val.comp ((p a : ℂ) • (T a).toLinearMap) = ℓ.val := by
    rw [hmres]
    by_cases he : ε = 1
    · let z : ConnectedElements B x := ⟨s, hplus he⟩
      have hη : ∀ h, β (θ r h) = β h := fun h =>
        Subtype.ext (by simpa only [he, one_mul, inv_one, mul_one] using hθᵣ h)
      obtain ⟨ht, hne, p, T, _, hsum, hfix⟩ :=
        connected B D G₀ M allowed hecr htensor x hx hxpos hxt hpair hsa z hex ν₀ hν₀ Uᵣ χᵣ
          hadm Sᵣ ρᵣ tag (fun a => label a z) hr htag hequiv (fun b k => hlabel b k z)
          (fun a ha => htrivial a ha z) (μ r) (θ r) (N r) (ψ r) β axisᵣ hβ hη haxisᵣ hχᵣ
          (fun a => ρ a r) (fun a => (hρ a r).1) hβeq
      rw [he]
      exact ⟨ht, hne, p, T, hsum, hfix⟩
    · have hslot := assemble B D G₀ M allowed hecr x hx hxpos hxt hpair hsa hmf hinj s ε
        hcomp hex ν₀ hν₀ Uᵣ χᵣ hdet hadm Sᵣ ρᵣ tag label hr htag hequiv hlabel (houter he).2
        (μ r) (θ r) (N r) (ψ r) β axisᵣ hβ hθᵣ haxisᵣ hχᵣ (fun a => ρ a r) hβeq
      exact residualSlot B D G₀ M allowed hecr htensor (μ r) (θ r) (N r) (ψ r)
        (fun a => ρ a r) (fun a => (hρ a r).1) c _ hslot
  have hmatch : ∀ i f z, Match i f z → ∃ g : SchwartzBruhat (Z i),
      (∀ γ, O.factorSum i γ f = E₁.factorSum i γ g) ∧
      ∑ a, q i a * Character.distribution (κ i) (τ i a) (ha i a) g = z := by
    intro i f z hf
    by_cases hi : i = r
    · subst i
      rw [hmres] at hf
      obtain ⟨g, hg, hv⟩ := residual B D allowed x s ε δ Fᵣ Gᵣ hmatchᵣ
        (Hecke.TestFunction.pullback β.symm.toHomeomorph f) z hf
      refine ⟨g, fun γ => ?_, (hspec g).trans hv⟩
      rw [hsrc, htgt]
      exact hg γ
    obtain ⟨g, hg, hv⟩ := (block i hi (pick a₀)).2.2 f z hf
    exact ⟨g, hg, by simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hv⟩
  have hsum (w' : Lift P P) (A' : ∀ a, (w'.act (π a)).Equiv (π a))
      (hθ' : ∀ h i, α (w'.levi h) i = θ i (α h i)) (hd' : Defines w' A') :=
    (leviProductTransfer μ θ hcont κ Γ O E₁).2 q τ ha Match hmatch P w' ν α hμ hθ'
    π hπ A' c (fun f g hm =>
      (sum_fixed_tags tag (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹
        (fun a => twistedDistribution ν (π a) (hπ a) (A' a).toLinearMap
          (Hecke.TestFunction.pullback α.toHomeomorph f))).trans (hd' f g hm))
  have comp := classicalGenericAction_of_residual σ hσ P w ν r n len sign
    μ α θ hμ hθ hfin π hπ A ρ e hρ hdis U₀ χ₀ N ψ axis haxis hψ c Match hres hgl (hsum w A hθ hdef)
  obtain ⟨hrdeg, hbdeg⟩ := (standardDescent (Quadratic W)).2 G₀ M
  refine ⟨hrdeg, fun i hi => hbdeg _ (hn i hi), comp.1, ?_, ?_⟩
  · intro w' A' hz hd'
    apply comp.2.1 w' A' hz
    apply hsum w' A' _ hd'
    obtain ⟨z, hz, hw'⟩ := hz
    intro h i
    rw [← hθ]
    suffices w'.levi h = w.levi h by rw [this]
    apply Subtype.ext
    change w'.rep * (h : G) * w'.rep⁻¹ = w.rep * (h : G) * w.rep⁻¹
    have hc' : (h : G) * (z : G) = (z : G) * (h : G) :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hz h)
    rw [hw', mul_assoc w.rep (z : G) (h : G), ← hc', ← mul_assoc w.rep (h : G) (z : G),
      mul_inv_rev, ← mul_assoc _ (z : G)⁻¹ w.rep⁻¹, mul_inv_cancel_right]
  have hcomparison := comp.2.2
  have hfull := hcomparison.2
  have hgen : FixesGeneric (fun a => w.selfMap (π a) (R a) (A a)) Δ U χ := by
    apply hfull U χ C R Δ hp hd ho hker
    intro a ha
    have hw : IsSmooth ((w.act (π a)).comp P.split.projection) := by
      intro v
      obtain ⟨K, hK⟩ := hs a (A a v)
      refine ⟨K, fun k => (A a).injective ?_⟩
      exact ((A a).toIntertwiningMap.isIntertwining _ _ (P.split.projection k.val) v).trans (hK k)
    let E₁ := (bruhatHeredity P.P U P.split.projection P.half χ U₀ χ₀ (π a) hp hu hc hl hχ
      hgeom (hs a)).some
    let E₂ := (bruhatHeredity P.P U P.split.projection P.half χ U₀ χ₀ (w.act (π a))
      hp hu hc hl hχ hgeom hw).some
    have h₀ := E₁.toEquiv.nontrivial_congr.mpr ha
    have hdim := hm a h₀
    exact ⟨E₁.finrank_eq.symm.trans hdim,
      ((pullFunctional U₀ χ₀ (A a)).trans E₂).finrank_eq.symm.trans hdim, hw, hjac a h₀⟩
  have hered (a : J) := (bruhatHeredity P.P U P.split.projection P.half χ U₀ χ₀ (π a)
    hp hu hc hl hχ hgeom (hs a)).some
  have hd₀ := (hered (pick a₀)).finrank_eq.symm.trans (hm (pick a₀) h₀)
  have hselected : FixesGeneric T Δ' U χ :=
    fun a => hgen ⟨pick a.1, a.2⟩
  obtain ⟨z, hz, _, ⟨a, ha, hg, hun, hv⟩, _, f, hf, _, hvf⟩ :=
    genericCoefficient dg U χ Y hY T Δ' a₀ hd₀
      (fun b hb h => hb (huniq b ((hered (pick b)).toEquiv.nontrivial_congr.mpr h))) hselected
  exact ⟨⟨a₀, h₀, huniq, htriv⟩, hcomparison.1, hgen, z, hz,
    ⟨a, hg, hun, hv, by rw [ha]; exact htriv⟩, f, hf, hvf⟩

/-- The positive-degree residual comparison from the occurrence sum. -/
theorem classicalTransfer :
    ClassicalTransferStatement.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k,d₀,d₁,a₁,l₁,e₁,k₁,v₁,p} :=
  classicalTransfer_of_inputs residualGenericOrbits connectedResidualSlot residualAssembly
    glCycleSource cycleFactorTransfer residualFactorTransfer leviGenericMember

end Langlands.Endoscopy.Tempered
