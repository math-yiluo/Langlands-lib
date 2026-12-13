import Langlands.Representation.Jacquet.SplitIwahoriContraction

/-! # Common compact open subgroups for a family of contractions -/

namespace Langlands.Jacquet

open BruhatTits.SpecialCompact Filter Topology

universe uG uH w

variable {ι : Type w} {G : Type uG} [Group G] [TopologicalSpace G]

/-- The subgroups adapted to every member of a family form a basis at one. -/
def HasSimultaneousIwahoriBasis (N M O : Subgroup G) (g : ι → G) : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ (L : Set G) ⊆ U ∧
    ∀ i, IsIwahoriContraction L N M O (g i)

/-- Pull a common basis back along a closed embedding. -/
theorem HasSimultaneousIwahoriBasis.comap {H : Type uH} [Group H] [TopologicalSpace H]
    (f : G →* H) (hf : IsClosedEmbedding f) (N M Nbar : Subgroup H) (g : ι → G)
    (hunique : Function.Injective (orderedIntersectionProduct ⊤ M N Nbar))
    (hJ : ∃ J : OpenSubgroup G, HasIwahoriIntersectionDecomposition J.toSubgroup
      (M.comap f) (N.comap f) (Nbar.comap f))
    (hBasis : HasSimultaneousIwahoriBasis N M Nbar (fun i => f (g i))) :
    HasSimultaneousIwahoriBasis (N.comap f) (M.comap f) (Nbar.comap f) g := by
  intro U hU
  obtain ⟨J, hJ⟩ := hJ
  have hSmaller (W : Set G) (hW : W ∈ 𝓝 (1 : G)) :
      ∃ V ∈ 𝓝 (1 : H), f ⁻¹' V ⊆ W := by
    rw [hf.isEmbedding.isInducing.nhds_eq_comap, Filter.mem_comap] at hW
    simpa only [map_one] using hW
  obtain ⟨W, hW, hWU⟩ := hSmaller (U ∩ J) (inter_mem hU J.mem_nhds_one)
  obtain ⟨K, hK, hKW, hg⟩ := hBasis W hW
  let L := K.comap f hf.continuous
  have hLU : (L : Set G) ⊆ U ∩ J := fun _ hx => hWU (hKW hx)
  refine ⟨L, hf.isProperMap.isCompact_preimage hK, hLU.trans Set.inter_subset_left, ?_⟩
  intro i
  specialize hg i
  let g := g i
  refine ⟨hg.mem_levi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨l, m, u⟩, he⟩ := hJ.2 ⟨x, (hLU hx).2⟩
    have hxEq : x = l.val * m.val * u.val := (congrArg Subtype.val he).symm
    obtain ⟨l', hl', m', hm', u', hu', hxEq'⟩ := hg.factor (f x) hx
    let a : ↥(⊤ ⊓ Nbar) × ↥(⊤ ⊓ M) × ↥(⊤ ⊓ N) :=
      (⟨f l.val, trivial, l.property.2⟩, ⟨f m.val, trivial, m.property.2⟩,
        ⟨f u.val, trivial, u.property.2⟩)
    let b : ↥(⊤ ⊓ Nbar) × ↥(⊤ ⊓ M) × ↥(⊤ ⊓ N) :=
      (⟨l', trivial, hl'.2⟩, ⟨m', trivial, hm'.2⟩, ⟨u', trivial, hu'.2⟩)
    have hab : a = b := hunique (Subtype.ext (by
      change f l.val * f m.val * f u.val = l' * m' * u'
      rw [← map_mul, ← map_mul, ← hxEq, hxEq']))
    have hl : f l.val = l' := congrArg (fun t => t.1.val) hab
    have hm : f m.val = m' := congrArg (fun t => t.2.1.val) hab
    have hu : f u.val = u' := congrArg (fun t => t.2.2.val) hab
    have hlK : f l.val ∈ K := by rw [hl]; exact hl'.1
    have hmK : f m.val ∈ K := by rw [hm]; exact hm'.1
    have huK : f u.val ∈ K := by rw [hu]; exact hu'.1
    exact ⟨l.val, ⟨hlK, l.property.2⟩, m.val, ⟨hmK, m.property.2⟩,
      u.val, ⟨huK, u.property.2⟩, hxEq⟩
  · intro u hu
    change f (g * u * g⁻¹) ∈ K.toSubgroup ⊓ N
    simpa only [map_mul, map_inv] using hg.upper (f u) hu
  · intro m hm
    change f (g⁻¹ * m * g) ∈ K.toSubgroup ⊓ M
    simpa only [map_mul, map_inv] using hg.levi (f m) hm
  · intro l hl
    change f (g⁻¹ * l * g) ∈ K.toSubgroup ⊓ Nbar
    simpa only [map_mul, map_inv] using hg.lower (f l) hl
  · intro n hn
    obtain ⟨r, hr⟩ := hg.exhaust (f n) hn
    refine ⟨r, ?_⟩
    change f (g ^ r * n * (g ^ r)⁻¹) ∈ K
    simpa only [map_mul, map_inv, map_pow] using hr
  · intro A
    obtain ⟨V, hV, hVA⟩ := hSmaller A A.mem_nhds_one
    obtain ⟨B, _, hBV, _⟩ := hBasis V hV
    obtain ⟨s, hs⟩ := hg.contract B
    refine ⟨s, fun l hl => hVA (hBV ?_)⟩
    change f ((g ^ s)⁻¹ * l * g ^ s) ∈ B
    simpa only [map_mul, map_inv, map_pow] using hs (f l) hl

open Langlands.GeneralLinear Langlands.Conductor Filter Topology

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]


/-- Common diagonalization with the same strictly ordered valuation blocks produces a
simultaneous basis, even for an infinite family. -/
theorem hasSimultaneousIwahoriBasis_of_conj_diagonal (φ : F →+* E) (hφ : IsClosedEmbedding φ)
    {m : ℕ} (B : BlockShape (m + 1)) (g : ι → GeneralLinear (m + 1) F)
    {h : GeneralLinear (m + 1) E} (hh : h ∈ B.leviSubgroup E) (d : ι → Fin (m + 1) → Eˣ)
    (hd : ∀ i, h⁻¹ * Matrix.GeneralLinearGroup.map φ (g i) * h = Iwasawa.diagonalUnits (d i))
    (hblock : ∀ i x z, B.coordinateBlock x = B.coordinateBlock z →
      ValuativeRel.valuation E (d i x : E) = ValuativeRel.valuation E (d i z : E))
    (hlt : ∀ i x z, B.coordinateBlock x < B.coordinateBlock z →
      ValuativeRel.valuation E (d i x : E) < ValuativeRel.valuation E (d i z : E)) :
    HasSimultaneousIwahoriBasis (B.unipotentSubgroup F) (B.leviSubgroup F)
      (B.oppositeUnipotentSubgroup F) g := by
  have := LocalFieldTopology.t2Space F
  let f : GeneralLinear (m + 1) F →* GeneralLinear (m + 1) E :=
    (MulAut.conj h⁻¹).toMonoidHom.comp (Matrix.GeneralLinearGroup.map φ)
  have hf_apply : ∀ x, f x = h⁻¹ * Matrix.GeneralLinearGroup.map φ x * h := fun x => by
    simp only [f, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, inv_inv]
  have hf : IsClosedEmbedding f := by
    have hmap : IsClosedEmbedding
        (Matrix.GeneralLinearGroup.map (n := Fin (m + 1)) φ) := hφ.generalLinearGroup_map
    have hc := (Homeomorph.mulRight h).isClosedEmbedding.comp
      ((Homeomorph.mulLeft h⁻¹).isClosedEmbedding.comp hmap)
    convert hc using 1
    funext x
    rw [hf_apply]
    rfl
  have hinj : Function.Injective φ := hφ.injective
  have hN : (B.unipotentSubgroup E).comap f = B.unipotentSubgroup F := by
    ext x
    rw [Subgroup.mem_comap, hf_apply, ← (Subgroup.mem_normalizer_iff''.mp
      (B.leviSubgroup_le_normalizer_unipotentSubgroup E hh) _),
      B.map_mem_unipotentSubgroup_iff hinj]
  have hNbar : (B.oppositeUnipotentSubgroup E).comap f = B.oppositeUnipotentSubgroup F := by
    ext x
    rw [Subgroup.mem_comap, hf_apply, ← (Subgroup.mem_normalizer_iff''.mp
      (B.leviSubgroup_le_normalizer_oppositeUnipotentSubgroup E hh) _),
      B.map_mem_oppositeUnipotentSubgroup_iff hinj]
  have hM : (B.leviSubgroup E).comap f = B.leviSubgroup F := by
    ext x
    rw [Subgroup.mem_comap, hf_apply, ← B.map_mem_leviSubgroup_iff hinj x]
    constructor
    · intro hx
      have hx' := (B.leviSubgroup E).mul_mem ((B.leviSubgroup E).mul_mem hh hx)
        ((B.leviSubgroup E).inv_mem hh)
      simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using hx'
    · intro hx
      exact (B.leviSubgroup E).mul_mem
        ((B.leviSubgroup E).mul_mem ((B.leviSubgroup E).inv_mem hh) hx) hh
  have hfg (i) : f (g i) = Iwasawa.diagonalUnits (d i) := (hf_apply _).trans (hd i)
  have key := HasSimultaneousIwahoriBasis.comap f hf (B.unipotentSubgroup E)
    (B.leviSubgroup E) (B.oppositeUnipotentSubgroup E) g (B.iwahoriProduct_injective E ⊤)
    ?_ ?_
  · rw [hN, hM, hNbar] at key
    exact key
  · rw [hN, hM, hNbar]
    exact ⟨principalLevelOpenSubgroup F m 1,
      BlockShape.principalLevelSubgroup_iwahoriProduct_bijective F m B 1 one_pos⟩
  · intro W hW
    obtain ⟨a, ha, haW⟩ := exists_pos_principalLevelOpenSubgroup_subset (k := E) m hW
    refine ⟨principalLevelOpenSubgroup E m a, isCompact_principalLevelOpenSubgroup E m a,
      haW, ?_⟩
    intro i
    simp only [hfg]
    exact diagonalUnits_isIwahoriContraction B (d i) (hblock i) (hlt i) ha

end Langlands.Jacquet
