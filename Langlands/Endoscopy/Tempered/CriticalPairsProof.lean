import Langlands.Endoscopy.Tempered.CriticalPairsStatement

/-! # Selecting the rows of the coupled comparisons -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Simultaneous MokComponents

universe j x c g v f h s a w y k r d b e u t u' t' m n l p i o z U V

theorem criticalPairs : CriticalPairsStatement.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,u',t',m,n,l,p,i,o,z,U,V} := by
  intro labels readout hc hs ht ι _ B A cse N F D hpat
  have hlabel := labels B (Fintype.card ι) rfl
  have hread := readout hc hs ht A cse D
  let q := Fintype.card {i // B.mult i = 2}
  constructor
  · rintro ⟨hell, hdbl, hcomp, hexc⟩
    constructor
    · intro hn
      cases cse with
      | regular =>
        obtain ⟨hq, hle, _⟩ := hlabel.1 hpat q rfl
        refine .inl ⟨rfl, ?_⟩
        by_cases h : Fintype.card ι = 1
        · obtain ⟨P, hp⟩ := hdbl rfl h
          exact .inr ⟨P, (hread P.C).2.1 hp⟩
        · obtain ⟨P, hp⟩ := hell rfl (by omega)
          exact .inl ⟨P, (hread P.C).2.1 hp⟩
      | symplecticDouble =>
        obtain ⟨hpos, _⟩ := hlabel.2.1 hpat
        have hne : Fintype.card ι ≠ 1 := fun h => hn ⟨rfl, h⟩
        obtain ⟨P, hg, hp⟩ := hexc (.inl ⟨rfl, by omega⟩)
        exact .inr ⟨.inl rfl, P, hg, (hread P.C).2.1 hp⟩
      | orthogonalTriple =>
        obtain ⟨hpos, _⟩ := hlabel.2.2 hpat
        obtain ⟨P, hg, hp⟩ := hexc (.inr ⟨rfl, hpos⟩)
        exact .inr ⟨.inr rfl, P, hg, (hread P.C).2.1 hp⟩
    · rintro ⟨h, hr⟩
      obtain ⟨P, hg, hp⟩ := hcomp h hr
      exact ⟨h, P, hg, (hread P.Cv).2.1 hp⟩
  · rintro hsp ⟨hell, hdbl, hcomp, htwo, hthree⟩
    constructor
    · intro hn
      cases cse with
      | regular =>
        obtain ⟨hq, hle, tag, horder, htag⟩ := hlabel.1 hpat q rfl
        refine .inl ⟨rfl, ?_⟩
        by_cases h : Fintype.card ι = 1
        · have hq1 : q = 1 := by omega
          obtain ⟨_, _, tag₁, horder₁, htag₁⟩ := (labels B 1 h).1 hpat 1 hq1
          obtain ⟨P, hp⟩ := hdbl rfl h hq1 tag₁ horder₁ (htag₁ hsp)
          exact .inr ⟨P, tag₁, (hread P.C).2.2 _ _ _ (htag₁ hsp) hp, horder₁⟩
        · obtain ⟨P, hp⟩ := hell rfl q _ rfl rfl hq hle (by omega) tag horder (htag hsp)
          exact .inl ⟨q, _, P, tag, (hread P.C).2.2 _ _ _ (htag hsp) hp, horder⟩
      | symplecticDouble =>
        obtain ⟨hpos, tag, _, _, _, htag⟩ := hlabel.2.1 hpat
        have hne : Fintype.card ι ≠ 1 := fun h => hn ⟨rfl, h⟩
        have hge : 2 ≤ Fintype.card ι := by omega
        obtain ⟨P, hp⟩ := htwo rfl _ rfl hge tag (htag hsp)
        exact .inr (.inl ⟨rfl, _, hge, P, _, (hread P.C).2.2 _ _ _ (htag hsp) hp⟩)
      | orthogonalTriple =>
        obtain ⟨hpos, tag, _, htr, _, htag⟩ := hlabel.2.2 hpat
        obtain ⟨P, hp⟩ := hthree rfl _ rfl hpos tag htr (htag hsp)
        exact .inr (.inr ⟨rfl, _, hpos, P, tag, (hread P.C).2.2 _ _ _ (htag hsp) hp⟩)
    · rintro ⟨h, hr⟩
      have hd : B.Pattern .symplecticDouble := h ▸ hpat
      obtain ⟨_, tag, _, _, _, htag⟩ := (labels B 1 hr).2.1 hd
      obtain ⟨P, hp⟩ := hcomp h hr tag (htag hsp)
      exact ⟨h, P, _, (hread P.Cv).2.2 _ _ _ (htag hsp) hp⟩

end Langlands.Endoscopy.Tempered
