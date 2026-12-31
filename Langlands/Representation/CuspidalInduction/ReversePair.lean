import Langlands.Representation.CuspidalInduction.Preservation
/-! Reverse the ordered product by inversion. Both decomposition orders
correspond to the very same Levi type. -/
noncomputable section
namespace CuspidalInduction.AtPoint
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]
    {K L U Q : Subgroup G} (D : AtPoint K L U Q)

def reversePair : Parahoric.Pair (Subgroup.inclusion D.sub) :=
  ⟨D.D.V,D.D.U,D.D.cont,D.D.normV,D.D.normU⟩

theorem reverseProduct : D.reversePair.IsProduct := by
  let i := Subgroup.inclusion D.sub
  let e : (D.D.V × L × D.D.U) ≃ (D.D.U × L × D.D.V) :=
    { toFun x := (x.2.2⁻¹,x.2.1⁻¹,x.1⁻¹)
      invFun y := (y.2.2⁻¹,y.2.1⁻¹,y.1⁻¹)
      left_inv x := by simp
      right_inv y := by simp }
  let f := fun t : D.D.U × L × D.D.V => t.1.val * i t.2.1 * t.2.2.val
  have hf : Function.Bijective f := D.product.2.2
  have hg : Function.Bijective (Inv.inv ∘ f ∘ e) :=
    (Equiv.inv K).bijective.comp (hf.comp e.bijective)
  have eq : Inv.inv ∘ f ∘ e =
      fun x : D.D.V × L × D.D.U => x.1.val * i x.2.1 * x.2.2.val := by
    funext x
    simp [Function.comp,f,e,mul_assoc]
  exact ⟨D.product.2.1,D.product.1,eq ▸ hg⟩

def swap : AtPoint K L Q U :=
  ⟨D.sub,D.reversePair,D.reverseProduct,D.neg,D.pos⟩

theorem compatible : D.D.Compatible D.swap.D := by
  have a (R S : Subgroup K) : Parahoric.Pair.Factors R S R :=
    fun g hg => ⟨1,(R ⊓ S).one_mem,g,⟨hg,hg⟩,one_mul _⟩
  have b (R S : Subgroup K) : Parahoric.Pair.Factors R R S :=
    fun g hg => ⟨g,⟨hg,hg⟩,1,(R ⊓ S).one_mem,mul_one _⟩
  exact ⟨a _ _,b _ _,a _ _,b _ _⟩

include D in
theorem decompose : ∀ g ∈ K, ∃ u ∈ U ⊓ K, ∃ l,
    (∀ a, a ∈ U ⊓ K ↔ l*a*l⁻¹ ∈ U ⊓ K) ∧ ∃ q ∈ Q ⊓ K, u*l*q = g := by
  intro g hg
  obtain ⟨⟨u,l,q⟩,eq⟩ := D.product.2.2.2 ⟨g,hg⟩
  rw [← D.pos,← D.neg]
  refine ⟨u.val.val,Subgroup.mem_map_of_mem K.subtype u.property,l.val,?_,
    q.val.val,Subgroup.mem_map_of_mem K.subtype q.property,congrArg Subtype.val eq⟩
  have h : l.val ∈ Subgroup.normalizer (D.D.U.map K.subtype : Set G) :=
    Subgroup.le_normalizer_map K.subtype ⟨Subgroup.inclusion D.sub l,D.D.normU l,rfl⟩
  exact Subgroup.mem_normalizer_iff.mp h

variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    [CompactSpace K] [CompactSpace L]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}

theorem swap_part (hK : InvertibleProOrder κ K) (smooth : IsSmooth π) (N : S κ L) :
    D.part hK smooth N = D.swap.part hK smooth N :=
  Blocks.compatible hK (D.levi_units hK) D.D D.swap.D D.product N (Factors.restricted K smooth) D.compatible D.swap.product

end CuspidalInduction.AtPoint
