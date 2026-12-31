import Langlands.Representation.CuspidalInduction.CompactModulo

/-! A subgroup with compact representatives modulo a subgroup fixing
y has finite orbit on y when the stabilizer of y is open. -/
noncomputable section
namespace CuspidalInduction.Cover.CompactModulo
open MulAction
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
    {H Z : Subgroup G}

theorem finite_orbit (b : CompactModulo Z (H : Set G)) (y : X)
    (le : Z ≤ stabilizer G y) (op : IsOpen (stabilizer G y : Set G)) :
    (orbit H y).Finite := by
  obtain ⟨C,hc,cover⟩ := b
  have sub : orbit H y ⊆ (fun g : G => g • y) '' C := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨g,hg,z,hz,eq⟩ := cover a.property
    refine ⟨g,hg,?_⟩
    change g • y = a.val • y
    rw [← eq,mul_smul,mem_stabilizer_iff.mp (le hz)]
  suffices fin : ((fun g : G => g • y) '' C).Finite from fin.subset sub
  apply hc.induction_on (p := fun S => ((fun g : G => g • y) '' S).Finite)
  · simp
  · exact fun A B h b => b.subset (Set.image_mono h)
  · intro A B a b
    rw [Set.image_union]
    exact a.union b
  intro g _
  let U := {k : G | g⁻¹ * k ∈ stabilizer G y}
  have ho : IsOpen U := op.preimage (continuous_const.mul continuous_id)
  have hg : g ∈ U := by
    change g⁻¹*g ∈ stabilizer G y
    rw [inv_mul_cancel]
    exact (stabilizer G y).one_mem
  refine ⟨U,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hg),?_⟩
  apply (Set.finite_singleton (g • y)).subset
  rintro _ ⟨k,hk,rfl⟩
  have eq : (g⁻¹*k) • y = y := mem_stabilizer_iff.mp hk
  change k • y = g • y
  simpa only [← mul_smul,mul_inv_cancel_left] using congrArg (fun z => g • z) eq

end CuspidalInduction.Cover.CompactModulo
