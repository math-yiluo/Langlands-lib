import Langlands.AlgebraicGeometry.StratifiedMonodromyInertia
import Langlands.AlgebraicGeometry.NormalizationMonodromyProof
import Langlands.AlgebraicGeometry.EtaleInertiaTestProof

/-! # Stratified monotonicity of the inertia and component stabilizer -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v
namespace Langlands.AlgebraicGeometry
open StratifiedMonodromy

theorem stratifiedMonodromy : StratifiedMonodromyStatement.{u,v} := by
  intro k _ _ X A Y N x _ _ hx a _ _ q _ _ _ G _ _ D p _ _ R M
  refine ⟨existsUnique_lift D M hx, ?_⟩
  intro b hb
  obtain ⟨F, hF⟩ := constant_pair normalizationMonodromy.{u,v} D R M
    (fun _ _ _ sq => reduced_family D hx sq) b hb
  have hm : Monotone F := by
    intro i j hij
    obtain ⟨s, hs, hi⟩ := representative a R i
    obtain ⟨s', hs', hj⟩ := representative a R j
    rw [← hi, ← hj, ← hF k s, ← hF k s']
    exact pair_mono D M etaleInertiaTest.{u,v} hx R hb hs hs' (by rwa [hi, hj])
  exact ⟨F, hm, hF, R.strata.monotone_loci hm⟩

end Langlands.AlgebraicGeometry
