import Langlands.Covering.KazhdanPatterson.KPFinitePlaceExceptionalSphericalWhittaker
import Langlands.Covering.KazhdanPatterson.KPLocalSphericalWhittakerRankZero

/-! # The exceptional spherical Whittaker identity at almost every place -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Langlands.KazhdanPatterson

open Filter KTheory NumberField
open Langlands.Covering.GenuineAutomorphic

universe u

attribute [local instance] trivialCoefficientAction

/-- Kazhdan–Patterson, Theorem I.4.2 at the identity with Proposition I.2.4, for
the kernel coefficients at almost every place of the number field cover. -/
theorem kpLocalExceptionalSphericalWhittaker :
    KPLocalExceptionalSphericalWhittakerStatement.{u} := by
  classical
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hproj ε hε
    ω l hEis hExp hex H hH hC hB ω' hstar ψ hψ hψK hψnt
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have hgood := eventually_kpLocalSphericalComparison D (H := H) hH hOpen hB ω' hstar.1 ψ hψ
  have hbad := eventually_cofinite.mp hgood
  refine ⟨hbad.toFinset, ?_⟩
  intro v hv μ hμ cv hcv hker
  obtain ⟨htame, hOpenv, hT, hχ, hψO⟩ :=
    Classical.not_not.mp (fun h => hv (hbad.mem_toFinset.mpr h))
  cases r with
  | zero =>
    exact kpLocalSphericalWhittaker_rankZero D hA H hH v htame
      (kpLocalSphericalCharacter D H hB ω' v) hχ μ (ψ.compAddMonoidHom (kpAdeleSingle v)) cv hcv
  | succ m =>
    cases v with
    | inr w => exact (show False from htame).elim
    | inl p =>
      let ε' : FaithfulCoefficientCharacter (rootsOfUnity n K) := ⟨ε, hε⟩
      exact WeilHilbertSymbol.kpFinitePlaceExceptionalSphericalWhittaker hζ p c hc ρ hJ s hs
        htame hH hB ω' hC hstar.2.1 ε' hEis.2.1 hcoeff hex hOpenv (hproj (Sum.inl p)).continuous
        hT hχ μ hμ (ψ.compAddMonoidHom (kpAdeleSingle (Sum.inl p)))
        (hψ.comp (continuous_kpAdeleSingle (Sum.inl p))) hψO cv hcv hker

end Langlands.KazhdanPatterson
